# Fischer Deobfuscator — Discord bot

A Rust (serenity) Discord bot that deobfuscates Luraph-protected Lua scripts.
Attach a `.lua` / `.luau` file in any channel the bot can see and it replies
with the deobfuscated output (including the Fischer Deobfuscator watermark).

## Features

- **Auto-deobfuscation**: messages with `.lua`/`.luau` attachments are
  processed automatically (disable with `AUTO_DEOBF=0`).
- **Commands**: `!deobf [backend]` (attachments on the message or the
  replied-to message), `!ping`, `!status`, `!help`.
- **Multiple backends**: executables listed in `deobfuscators.json`
  (`{input}`/`{output}` arg placeholders); the stock Luraph backend runs
  `luraph-deob <in> -o <out>`.
- **Control website** (`http://localhost:8077` by default): live status
  (gateway state, guilds, job counters, backend availability), Start/Stop
  the Discord gateway, browser-based deobfuscation, and a log tail.
- **Config via `.env`** or environment variables (see `.env.example`).

## Setup

1. Create a Discord application/bot at
   <https://discord.com/developers/applications>, copy its token, and invite
   it with the **Message Content** privileged intent enabled (Bot settings →
   Privileged Gateway Intents), plus View Channel / Send Messages /
   Attach Files / Read Message History permissions.
2. Copy `.env.example` to `.env` next to the executable and set
   `DISCORD_TOKEN`. Optionally set `LURAPH_BIN` to the path of your
   `luraph-deob` binary (auto-detected in this repo layout).
3. Build & run:

   ```sh
   cargo build --release            # online (crates.io)
   cargo build --release --offline  # offline via the vendored deps in vendor/
   ./target/release/fischer-bot
   ```

   The bot looks for `deobfuscators.json` next to the executable (a default
   registry is committed here) and `luraph-deob` in `PATH`, `LURAPH_BIN`, or
   the repo-standard `luraph/native/target/release/luraph-deob`.

4. Open the control site at <http://localhost:8077> and press **Start bot**
   (it also auto-starts when a token is configured).

## Configuration

| Variable | Default | Meaning |
| --- | --- | --- |
| `DISCORD_TOKEN` | — | Bot token (required for the gateway) |
| `LURAPH_BIN` | auto-detect | Path to `luraph-deob` |
| `DEOBFUSCATORS_JSON` | `deobfuscators.json` | Backend registry file |
| `CONTROL_HOST` / `CONTROL_PORT` | `0.0.0.0` / `8077` | Control website bind |
| `JOB_TIMEOUT_SECS` | `180` | Per-job subprocess timeout |
| `MAX_CONCURRENT` | `2` | Concurrent deobfuscation jobs |
| `AUTO_DEOBF` | `true` | Auto-process `.lua` attachments |
| `DEFAULT_BACKEND` | `luraph` | Backend used when none is named |

## Vendored dependencies

`vendor/` contains the full dependency graph (210 crates) so the bot builds
with `--offline` anywhere. A few crates whose upstreams were unreachable in
the build environment (`secrecy`, `utf-8`, `adler2`, `spin`) are minimal
API-compatible local implementations, and `ring` ships x86_64-linux
pre-generated assembly. Online builds ignore `vendor/` entirely if you
delete `bot/.cargo/config.toml`.
