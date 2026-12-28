//! Fischer Deobfuscator — Discord bot entry point.
//!
//! Loads config (env / `.env`), starts the control website, and supervises
//! the Discord gateway connection (start/stop from the control site or
//! automatically at boot when a token is configured).

mod bot;
mod config;
mod control;
mod deobfuscators;
mod state;
mod util;

use std::sync::Arc;
use std::time::{Duration, Instant};

use serenity::client::Client;
use serenity::model::gateway::GatewayIntents;
use tokio::sync::{mpsc, Mutex, Semaphore};

use bot::Handler;
use config::Config;
use state::{AppState, Cmd, Stats};

#[tokio::main(flavor = "multi_thread")]
async fn main() {
    let cfg = Config::load();
    let backends = deobfuscators::load_backends(&cfg);

    println!("Fischer Deobfuscator bot starting…");
    if cfg.token.is_empty() {
        println!("warning: DISCORD_TOKEN is not set — gateway will not start. Set it in .env or the environment, then start from the control site.");
    }
    for b in &backends {
        let (exists, shown) = deobfuscators::luraph::binary_status(&b.bin);
        println!(
            "backend `{}`: {shown} ({})",
            b.name,
            if exists { "found" } else { "NOT FOUND" }
        );
    }

    let (gateway_tx, gateway_rx) = mpsc::unbounded_channel::<Cmd>();
    let state = Arc::new(AppState {
        config: cfg.clone(),
        backends,
        stats: Stats {
            started_at: Some(Instant::now()),
            ..Default::default()
        },
        logs: Arc::new(Mutex::new(std::collections::VecDeque::new())),
        job_gate: Semaphore::new(cfg.max_concurrent),
        http: reqwest::Client::new(),
        gateway_cmd: gateway_tx.clone(),
        bot_username: Mutex::new(None),
    });
    state::init(state.clone());
    state.log("bot process started");

    // Control website.
    {
        let st = state.clone();
        tokio::spawn(async move {
            control::serve(st).await;
        });
    }

    // Gateway supervisor (owns the serenity client lifecycle).
    {
        let token = cfg.token.clone();
        tokio::spawn(async move {
            gateway_supervisor(token, gateway_rx).await;
        });
    }

    if !cfg.token.is_empty() {
        let _ = gateway_tx.send(Cmd::Start);
    }

    tokio::signal::ctrl_c()
        .await
        .expect("failed to install ctrl-c handler");
    state.log("shutdown requested (ctrl-c)");
    let _ = gateway_tx.send(Cmd::Stop);
    tokio::time::sleep(Duration::from_millis(300)).await;
}

async fn gateway_supervisor(token: String, mut rx: mpsc::UnboundedReceiver<Cmd>) {
    let st = state::state();
    let mut handle: Option<tokio::task::JoinHandle<()>> = None;

    loop {
        // Reap a finished gateway client.
        if let Some(h) = &handle {
            if h.is_finished() {
                handle.take();
                st.set_gateway_running(false);
                st.log("gateway client exited");
            }
        }

        tokio::select! {
            cmd = rx.recv() => {
                match cmd {
                    Some(Cmd::Start) => {
                        if handle.is_none() {
                            if token.is_empty() {
                                st.log("cannot start gateway: DISCORD_TOKEN not set");
                            } else {
                                let tok = token.clone();
                                handle = Some(tokio::spawn(async move { run_client(tok).await }));
                            }
                        }
                    }
                    Some(Cmd::Stop) => {
                        if let Some(h) = handle.take() {
                            h.abort();
                        }
                        st.set_gateway_running(false);
                        st.log("gateway stopped");
                    }
                    None => break,
                }
            }
            _ = tokio::time::sleep(Duration::from_secs(1)) => {}
        }
    }
}

async fn run_client(token: String) {
    let st = state::state();
    let intents = GatewayIntents::GUILDS
        | GatewayIntents::GUILD_MESSAGES
        | GatewayIntents::DIRECT_MESSAGES
        | GatewayIntents::MESSAGE_CONTENT;

    let mut client = match Client::builder(&token, intents).event_handler(Handler).await {
        Ok(c) => c,
        Err(e) => {
            st.log(format!("failed to build Discord client: {e}"));
            return;
        }
    };

    st.set_gateway_running(true);
    st.log("gateway connecting…");
    if let Err(e) = client.start().await {
        st.log(format!("gateway exited with error: {e}"));
    }
    st.set_gateway_running(false);
}
