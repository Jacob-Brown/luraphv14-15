//! Fischer Deobfuscator Discord bot (serenity event handler).
//!
//! Behaviour:
//! * Any message carrying `.lua` / `.luau` attachments is deobfuscated
//!   automatically (when `AUTO_DEOBF` is enabled) and the result posted back.
//! * `!deobf [backend]` forces deobfuscation of the message's attachments
//!   (or those of the replied-to message).
//! * `!ping`, `!status`, `!help` utility commands.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Duration;

use serenity::async_trait;
use serenity::builder::{CreateAllowedMentions, CreateAttachment, CreateEmbed, CreateMessage};
use serenity::client::{Context, EventHandler};
use serenity::model::channel::{Attachment, Message, ReactionType};
use serenity::model::prelude::Ready;

use crate::deobfuscators::luraph::{pick_backend, run_job, JobOutcome};
use crate::state;
use crate::util::{human_bytes, sanitize_filename, split_stem_ext, tail_chars};

const MAX_FILES_PER_MESSAGE: usize = 5;
const MAX_ATTACHMENT_BYTES: u64 = 25 * 1024 * 1024;
const PREFIX: char = '!';

pub struct Handler;

#[async_trait]
impl EventHandler for Handler {
    async fn ready(&self, _ctx: Context, ready: Ready) {
        let st = state::state();
        let name = ready.user.name.clone();
        *st.bot_username.lock().await = Some(name.clone());
        st.set_guilds(ready.guilds.len() as u64);
        st.log(format!("discord ready as {name} ({} guilds)", ready.guilds.len()));
    }

    async fn guild_create(&self, _ctx: Context, guild: serenity::model::guild::Guild, is_new: Option<bool>) {
        let st = state::state();
        if is_new == Some(true) {
            let n = st.stats.guilds.load(std::sync::atomic::Ordering::Relaxed) + 1;
            st.set_guilds(n);
        }
        st.log(format!("guild joined/available: {} ({})", guild.name, guild.id));
    }

    async fn message(&self, ctx: Context, msg: Message) {
        if msg.author.bot {
            return;
        }
        let st = state::state();

        let content = msg.content.trim().to_string();
        let mut command: Option<String> = None;
        let mut args: Vec<String> = Vec::new();
        if let Some(rest) = content.strip_prefix(PREFIX) {
            let mut parts = rest.split_whitespace();
            if let Some(cmd) = parts.next() {
                command = Some(cmd.to_lowercase());
                args = parts.map(|s| s.to_string()).collect();
            }
        }

        // Attachments from this message, or from the replied-to message.
        let mut attachments: Vec<Attachment> = msg.attachments.clone();
        if attachments.is_empty() {
            if let Some(replied) = &msg.referenced_message {
                attachments = replied.attachments.clone();
            }
        }
        let lua_attachments: Vec<&Attachment> = attachments
            .iter()
            .filter(|a| is_lua_file(&a.filename))
            .collect();

        let wants_deobf = command.as_deref() == Some("deobf")
            || (st.config.auto_deobf
                && command.is_none()
                && !lua_attachments.is_empty());

        if wants_deobf {
            let backend_name = args.first().cloned();
            let files: Vec<Attachment> = if command.as_deref() == Some("deobf") {
                attachments.clone()
            } else {
                lua_attachments.iter().map(|a| (*a).clone()).collect()
            };
            process_attachments(&ctx, &msg, files, backend_name.as_deref()).await;
            return;
        }

        match command.as_deref() {
            Some("ping") => {
                let _ = msg.reply(&ctx.http, "pong! 🏓").await;
            }
            Some("help") => {
                let _ = msg.reply(&ctx.http, HELP).await;
            }
            Some("status") => {
                let text = status_text(&st);
                let _ = msg.reply(&ctx.http, text).await;
            }
            _ => {}
        }
    }
}

fn is_lua_file(name: &str) -> bool {
    let (_stem, ext) = split_stem_ext(name);
    matches!(ext.as_str(), "lua" | "luau")
}

async fn process_attachments(
    ctx: &Context,
    msg: &Message,
    files: Vec<Attachment>,
    backend_name: Option<&str>,
) {
    let st = state::state();
    if files.is_empty() {
        let _ = msg
            .reply(
                &ctx.http,
                "No file attachments found. Attach a `.lua` file or reply to a message that has one, then try `!deobf`.",
            )
            .await;
        return;
    }

    let backend = pick_backend(&st.backends, backend_name, &st.config.default_backend).clone();

    let _ = msg.react(&ctx.http, ReactionType::Unicode("👀".to_string())).await;

    // Typing indicator loop while jobs run.
    let stop_typing = Arc::new(AtomicBool::new(false));
    {
        let stop = stop_typing.clone();
        let http = ctx.http.clone();
        let channel_id = msg.channel_id;
        tokio::spawn(async move {
            while !stop.load(Ordering::Relaxed) {
                let _ = channel_id.broadcast_typing(http.as_ref()).await;
                tokio::time::sleep(Duration::from_secs(8)).await;
            }
        });
    }

    let mut outcomes: Vec<JobOutcome> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    for att in files.iter().take(MAX_FILES_PER_MESSAGE) {
        if att.size as u64 > MAX_ATTACHMENT_BYTES {
            notes.push(format!(
                "⏭️ `{}` skipped ({} > 25 MiB limit)",
                sanitize_filename(&att.filename),
                human_bytes(att.size as usize)
            ));
            continue;
        }
        let bytes = match att.download().await {
            Ok(b) => b,
            Err(e) => {
                notes.push(format!("❌ `{}` download failed: {e}", sanitize_filename(&att.filename)));
                continue;
            }
        };
        let outcome = run_job(&st, &backend, &att.filename, &bytes).await;
        outcomes.push(outcome);
    }
    if files.len() > MAX_FILES_PER_MESSAGE {
        notes.push(format!(
            "⏭️ {} more file(s) ignored (max {MAX_FILES_PER_MESSAGE} per message)",
            files.len() - MAX_FILES_PER_MESSAGE
        ));
    }
    stop_typing.store(true, Ordering::Relaxed);

    let any_ok = outcomes.iter().any(|o| o.ok);
    let _ = msg
        .react(
            &ctx.http,
            ReactionType::Unicode(if any_ok { "✅".to_string() } else { "❌".to_string() }),
        )
        .await;

    // Build reply: embed summary + output attachments (max 10 per message).
    let mut builder = CreateMessage::new().allowed_mentions(CreateAllowedMentions::new());
    let embed = build_embed(&backend.name, &outcomes, &notes);
    builder = builder.embed(embed);

    let mut sent_files = 0usize;
    for outcome in outcomes.iter().filter(|o| o.ok) {
        if sent_files >= 10 {
            break;
        }
        if let (Some(bytes), Some(name)) = (&outcome.output, &outcome.output_name) {
            builder = builder.add_file(CreateAttachment::bytes(bytes.clone(), name.clone()));
            sent_files += 1;
        }
    }
    if sent_files == 0 && !outcomes.is_empty() {
        // All failed: include the first error in the message body.
        let first_err = outcomes
            .iter()
            .find_map(|o| o.error.clone())
            .unwrap_or_else(|| "unknown error".to_string());
        builder = builder.content(format!("❌ Deobfuscation failed: {}", tail_chars(&first_err, 1500)));
    }

    let builder = builder.reference_message(msg);
    if let Err(e) = msg.channel_id.send_message(&ctx.http, builder).await {
        st.log(format!("failed to reply in channel {}: {e}", msg.channel_id));
    }
}

fn build_embed(backend: &str, outcomes: &[JobOutcome], notes: &[String]) -> CreateEmbed {
    let ok = outcomes.iter().filter(|o| o.ok).count();
    let failed = outcomes.len() - ok;
    let title = if failed == 0 {
        "✅ Deobfuscated".to_string()
    } else if ok == 0 {
        "❌ Deobfuscation failed".to_string()
    } else {
        "⚠️ Partially deobfuscated".to_string()
    };

    let mut embed = CreateEmbed::new()
        .title(title)
        .field("Backend", backend, true)
        .field("Results", format!("{ok} ok, {failed} failed"), true);

    let mut lines: Vec<String> = Vec::new();
    for o in outcomes {
        if o.ok {
            lines.push(format!(
                "✅ `{}` → `{}` ({:.1}s)",
                o.input_name,
                o.output_name.as_deref().unwrap_or("?"),
                o.elapsed_secs
            ));
        } else {
            lines.push(format!("❌ `{}`: {}", o.input_name, tail_chars(o.error.as_deref().unwrap_or("unknown error"), 300)));
        }
    }
    lines.extend(notes.iter().cloned());
    if !lines.is_empty() {
        embed = embed.description(tail_chars(&lines.join("\n"), 1800));
    }
    embed
}

fn status_text(st: &crate::state::AppState) -> String {
    let mut s = format!(
        "**Fischer Deobfuscator**\n\
         Uptime: {}s · Jobs: {} run / {} ok / {} failed\n\
         Backends:\n",
        st.uptime_secs(),
        st.stats.jobs_run.load(Ordering::Relaxed),
        st.stats.jobs_ok.load(Ordering::Relaxed),
        st.stats.jobs_failed.load(Ordering::Relaxed),
    );
    for b in &st.backends {
        let (exists, shown) = crate::deobfuscators::luraph::binary_status(&b.bin);
        s.push_str(&format!(
            "- `{}` → `{}` {}",
            b.name,
            shown,
            if exists { "✅" } else { "❌ not found" }
        ));
        s.push('\n');
    }
    s
}

const HELP: &str = "\
**Fischer Deobfuscator** 🤖\n\
Attach a `.lua` / `.luau` file and I'll deobfuscate it automatically.\n\n\
Commands:\n\
• `!deobf [backend]` — deobfuscate attachments on this message (or the replied-to message)\n\
• `!ping` — check I'm alive\n\
• `!status` — backends, binary availability and job stats\n\
• `!help` — this message\n\n\
Output files include the Fischer Deobfuscator watermark.";
