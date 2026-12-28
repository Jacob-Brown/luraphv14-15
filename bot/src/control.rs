//! Control website: a tiny hand-rolled HTTP/1.1 server (tokio TCP) serving
//! a status dashboard, gateway start/stop, log tail, and a browser-based
//! deobfuscation form. No extra dependencies beyond serde_json.

use std::sync::atomic::Ordering;
use std::sync::Arc;

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

use crate::deobfuscators::luraph::{binary_status, pick_backend, run_job};
use crate::state::{AppState, Cmd};
use crate::util::{b64_decode, b64_encode, human_bytes, tail_chars};

const INDEX_HTML: &str = r##"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Fischer Deobfuscator — Control</title>
<style>
  body { font-family: system-ui, sans-serif; background: #14171c; color: #e6e9ee; margin: 0; padding: 24px; }
  h1 { font-size: 20px; margin: 0 0 4px; }
  .sub { color: #8b94a3; font-size: 13px; margin-bottom: 18px; }
  .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(180px, 1fr)); gap: 12px; margin-bottom: 20px; }
  .card { background: #1c2027; border: 1px solid #2a303b; border-radius: 10px; padding: 12px 14px; }
  .card .k { color: #8b94a3; font-size: 12px; text-transform: uppercase; letter-spacing: .04em; }
  .card .v { font-size: 18px; margin-top: 4px; }
  .ok { color: #4ade80; } .bad { color: #f87171; } .warn { color: #facc15; }
  button { background: #2f6fed; color: #fff; border: 0; border-radius: 8px; padding: 8px 14px; cursor: pointer; font-size: 14px; }
  button.secondary { background: #2a303b; }
  button:hover { filter: brightness(1.15); }
  section { background: #1c2027; border: 1px solid #2a303b; border-radius: 10px; padding: 14px; margin-bottom: 14px; }
  h2 { font-size: 15px; margin: 0 0 10px; }
  pre { background: #0d0f12; border-radius: 8px; padding: 10px; font-size: 12px; overflow: auto; max-height: 260px; white-space: pre-wrap; }
  input[type=file], select { color: #e6e9ee; }
  .row { display: flex; gap: 10px; align-items: center; flex-wrap: wrap; }
  a.dl { color: #7db4ff; }
</style>
</head>
<body>
<h1>🎣 Fischer Deobfuscator <span style="color:#8b94a3;font-size:13px">control</span></h1>
<div class="sub">Discord bot dashboard · watermark: Fischer Deobfuscator</div>

<div class="grid" id="cards"></div>

<section>
  <h2>Gateway</h2>
  <div class="row">
    <button id="btn-start">▶ Start bot</button>
    <button id="btn-stop" class="secondary">⏹ Stop bot</button>
    <span id="gw-state" style="color:#8b94a3"></span>
  </div>
</section>

<section>
  <h2>Deobfuscate a file in the browser</h2>
  <div class="row">
    <input type="file" id="file" accept=".lua,.luau,.txt">
    <select id="backend"></select>
    <button id="btn-deobf">Deobfuscate</button>
  </div>
  <div id="deobf-result" style="margin-top:10px;font-size:13px;color:#8b94a3">No jobs run from the browser yet.</div>
</section>

<section>
  <h2>Logs</h2>
  <pre id="logs">loading…</pre>
</section>

<script>
const $ = id => document.getElementById(id);
function fmtUptime(s){ s=+s; const h=Math.floor(s/3600), m=Math.floor(s%3600/60), sec=s%60; return (h?h+'h ':'')+(m?m+'m ':'')+sec+'s'; }
async function refresh(){
  try {
    const r = await fetch('/api/status'); const st = await r.json();
    $('gw-state').textContent = st.gateway_running ? ('running as ' + (st.bot_username||'bot')) : 'stopped';
    $('cards').innerHTML = [
      ['Gateway', st.gateway_running ? '<span class="ok">● running</span>' : '<span class="bad">● stopped</span>'],
      ['Bot user', st.bot_username ? st.bot_username : '—'],
      ['Guilds', st.guilds],
      ['Uptime', fmtUptime(st.uptime_secs)],
      ['Jobs', st.jobs_run + ' run · ' + st.jobs_ok + ' ok · ' + st.jobs_failed + ' failed'],
      ['Token', st.token_set ? '<span class="ok">set</span>' : '<span class="bad">missing (DISCORD_TOKEN)</span>'],
      ['Luraph binary', st.backends.map(b => '<code>' + b.name + '</code>: ' + (b.exists ? '<span class="ok">found</span>' : '<span class="bad">missing</span>') +
        (b.bin ? ' <span style="color:#8b94a3;font-size:11px">' + b.bin + '</span>' : '')).join('<br>')],
    ].map(([k,v]) => '<div class="card"><div class="k">'+k+'</div><div class="v">'+v+'</div></div>').join('');
    const sel = $('backend');
    if (sel.options.length === 0) st.backends.forEach(b => { const o=document.createElement('option'); o.value=b.name; o.textContent=b.name; sel.appendChild(o); });
  } catch(e) { $('gw-state').textContent = 'API unreachable: ' + e; }
  try {
    const r = await fetch('/api/logs'); const j = await r.json();
    $('logs').textContent = j.logs.join('\n') || '(empty)';
  } catch(e) {}
}
$('btn-start').onclick = async () => { await fetch('/api/gateway', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({action:'start'})}); refresh(); };
$('btn-stop').onclick = async () => { await fetch('/api/gateway', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({action:'stop'})}); refresh(); };
$('btn-deobf').onclick = async () => {
  const f = $('file').files[0];
  const out = $('deobf-result');
  if (!f) { out.textContent = 'Pick a .lua file first.'; return; }
  out.textContent = 'Reading ' + f.name + ' (' + f.size + ' bytes)…';
  const buf = new Uint8Array(await f.arrayBuffer());
  let bin = '';
  for (let i=0;i<buf.length;i+=0x8000) bin += String.fromCharCode.apply(null, buf.subarray(i, i+0x8000));
  out.textContent = 'Deobfuscating…';
  const r = await fetch('/api/deobfuscate', {method:'POST', headers:{'Content-Type':'application/json'},
    body: JSON.stringify({filename: f.name, backend: $('backend').value, content_b64: btoa(bin)})});
  const j = await r.json();
  if (j.ok) {
    const bytes = Uint8Array.from(atob(j.output_b64), c => c.charCodeAt(0));
    const url = URL.createObjectURL(new Blob([bytes], {type:'text/plain'}));
    out.innerHTML = '✅ Done in ' + j.elapsed_secs + 's — <a class="dl" href="' + url + '" download="' + j.output_name + '">download ' + j.output_name + '</a>';
  } else {
    out.innerHTML = '❌ Failed: <pre>' + (j.error || 'unknown').replace(/</g,'&lt;') + '</pre>';
  }
  refresh();
};
refresh(); setInterval(refresh, 3000);
</script>
</body>
</html>
"##;

pub async fn serve(state: Arc<AppState>) {
    let addr = format!("{}:{}", state.config.control_host, state.config.control_port);
    let listener = match TcpListener::bind(&addr).await {
        Ok(l) => l,
        Err(e) => {
            state.log(format!("control site failed to bind {addr}: {e}"));
            return;
        }
    };
    state.log(format!("control site listening on http://{addr}"));
    loop {
        match listener.accept().await {
            Ok((stream, _)) => {
                let st = state.clone();
                tokio::spawn(async move {
                    let _ = handle_conn(st, stream).await;
                });
            }
            Err(e) => state.log(format!("control accept error: {e}")),
        }
    }
}

struct Request {
    method: String,
    path: String,
    body: Vec<u8>,
}

async fn read_request(stream: &mut TcpStream) -> Option<Request> {
    // Read headers until \r\n\r\n (cap 64 KiB).
    let mut buf: Vec<u8> = Vec::with_capacity(8192);
    let mut chunk = [0u8; 4096];
    let header_end = loop {
        if let Some(pos) = find_subsequence(&buf, b"\r\n\r\n") {
            break pos + 4;
        }
        if buf.len() > 64 * 1024 {
            return None;
        }
        match stream.read(&mut chunk).await {
            Ok(0) | Err(_) => return None,
            Ok(n) => buf.extend_from_slice(&chunk[..n]),
        }
    };
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = head.lines();
    let first = lines.next()?;
    let mut parts = first.split_whitespace();
    let method = parts.next()?.to_string();
    let path = parts.next()?.to_string();
    let mut content_len: usize = 0;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    if content_len > 32 * 1024 * 1024 {
        return None;
    }
    let mut body = buf[header_end..].to_vec();
    while body.len() < content_len {
        match stream.read(&mut chunk).await {
            Ok(0) | Err(_) => return None,
            Ok(n) => body.extend_from_slice(&chunk[..n]),
        }
    }
    body.truncate(content_len);
    Some(Request { method, path, body })
}

fn find_subsequence(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

async fn respond(stream: &mut TcpStream, code: u16, content_type: &str, body: &[u8]) -> std::io::Result<()> {
    let reason = match code {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        500 => "Internal Server Error",
        _ => "OK",
    };
    let head = format!(
        "HTTP/1.1 {code} {reason}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\nCache-Control: no-store\r\n\r\n",
        body.len()
    );
    stream.write_all(head.as_bytes()).await?;
    stream.write_all(body).await?;
    stream.flush().await
}

async fn json_response(stream: &mut TcpStream, code: u16, value: &serde_json::Value) -> std::io::Result<()> {
    let body = serde_json::to_string(value).unwrap_or_else(|_| "{}".into());
    respond(stream, code, "application/json", body.as_bytes()).await
}

async fn handle_conn(state: Arc<AppState>, mut stream: TcpStream) -> std::io::Result<()> {
    let req = match read_request(&mut stream).await {
        Some(r) => r,
        None => return Ok(()),
    };
    let path_only = req.path.split('?').next().unwrap_or("/");

    match (req.method.as_str(), path_only) {
        ("GET", "/") | ("GET", "/index.html") => {
            respond(&mut stream, 200, "text/html; charset=utf-8", INDEX_HTML.as_bytes()).await
        }
        ("GET", "/api/status") => {
            json_response(&mut stream, 200, &status_json(&state).await).await
        }
        ("GET", "/api/logs") => {
            let logs = state.log_lines().await;
            json_response(&mut stream, 200, &serde_json::json!({ "logs": logs })).await
        }
        ("POST", "/api/gateway") => {
            let body: serde_json::Value = serde_json::from_slice(&req.body).unwrap_or_default();
            let action = body.get("action").and_then(|v| v.as_str()).unwrap_or("");
            match action {
                "start" => {
                    let _ = state.gateway_cmd.send(Cmd::Start);
                    state.log("control: gateway start requested");
                }
                "stop" => {
                    let _ = state.gateway_cmd.send(Cmd::Stop);
                    state.log("control: gateway stop requested");
                }
                _ => {
                    return json_response(&mut stream, 400, &serde_json::json!({"ok": false, "error": "action must be start|stop"})).await;
                }
            }
            json_response(&mut stream, 200, &serde_json::json!({"ok": true})).await
        }
        ("POST", "/api/deobfuscate") => {
            let resp = deobfuscate(&state, &req.body).await;
            let code = if resp.get("ok") == Some(&serde_json::Value::Bool(true)) { 200 } else { 400 };
            json_response(&mut stream, code, &resp).await
        }
        _ => respond(&mut stream, 404, "text/plain", b"not found").await,
    }
}

async fn status_json(state: &AppState) -> serde_json::Value {
    let backends: Vec<serde_json::Value> = state
        .backends
        .iter()
        .map(|b| {
            let (exists, shown) = binary_status(&b.bin);
            serde_json::json!({ "name": b.name, "bin": shown, "exists": exists })
        })
        .collect();
    serde_json::json!({
        "bot_username": state.bot_username.lock().await.clone(),
        "gateway_running": state.stats.gateway_running.load(Ordering::Relaxed),
        "guilds": state.stats.guilds.load(Ordering::Relaxed),
        "uptime_secs": state.uptime_secs(),
        "jobs_run": state.stats.jobs_run.load(Ordering::Relaxed),
        "jobs_ok": state.stats.jobs_ok.load(Ordering::Relaxed),
        "jobs_failed": state.stats.jobs_failed.load(Ordering::Relaxed),
        "token_set": !state.config.token.is_empty(),
        "backends": backends,
    })
}

async fn deobfuscate(state: &AppState, body: &[u8]) -> serde_json::Value {
    let req: serde_json::Value = match serde_json::from_slice(body) {
        Ok(v) => v,
        Err(e) => return serde_json::json!({ "ok": false, "error": format!("invalid JSON: {e}") }),
    };
    let filename = req.get("filename").and_then(|v| v.as_str()).unwrap_or("input.lua").to_string();
    let b64 = req.get("content_b64").and_then(|v| v.as_str()).unwrap_or("");
    let bytes = match b64_decode(b64) {
        Some(b) => b,
        None => return serde_json::json!({ "ok": false, "error": "invalid base64 content" }),
    };
    if bytes.len() > 25 * 1024 * 1024 {
        return serde_json::json!({ "ok": false, "error": format!("file too large ({})", human_bytes(bytes.len())) });
    }
    let backend_name = req.get("backend").and_then(|v| v.as_str());
    let backend = pick_backend(&state.backends, backend_name, &state.config.default_backend).clone();
    state.log(format!("control: deobfuscating {filename} via {}", backend.name));
    let outcome = run_job(state, &backend, &filename, &bytes).await;
    if outcome.ok {
        serde_json::json!({
            "ok": true,
            "output_name": outcome.output_name,
            "output_b64": b64_encode(outcome.output.as_deref().unwrap_or(&[])),
            "elapsed_secs": (outcome.elapsed_secs * 10.0).round() / 10.0,
            "log_tail": tail_chars(&outcome.log_tail, 2000),
        })
    } else {
        serde_json::json!({
            "ok": false,
            "error": outcome.error.unwrap_or_else(|| "unknown error".into()),
            "elapsed_secs": (outcome.elapsed_secs * 10.0).round() / 10.0,
        })
    }
}
