"""Measure `lake serve` latency on a real module: open, then re-check after edits.

Run inside the view: python -m leanmr.inview -- python leanmr/probes/lsp_probe.py TauCeti/X/Y.lean
"""

import json
import subprocess
import sys
import threading
import time
from pathlib import Path


class Lsp:
    def __init__(self, cwd: Path):
        self.p = subprocess.Popen(
            ["lake", "serve"], cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL
        )
        self.next_id = 0
        self.lock = threading.Condition()
        self.diags: dict[str, list] = {}
        self.progress: dict[str, list] = {}
        self.versions: dict[str, int] = {}
        self.responses: dict[int, dict] = {}
        threading.Thread(target=self._reader, daemon=True).start()

    def _reader(self):
        out = self.p.stdout
        while True:
            header = b""
            while not header.endswith(b"\r\n\r\n"):
                ch = out.read(1)
                if not ch:
                    return
                header += ch
            n = int(
                [line for line in header.decode().split("\r\n") if line.lower().startswith("content-length")][0].split(
                    ":"
                )[1]
            )
            msg = json.loads(out.read(n))
            with self.lock:
                m = msg.get("method")
                if m == "textDocument/publishDiagnostics":
                    self.diags[msg["params"]["uri"]] = msg["params"]["diagnostics"]
                elif m == "$/lean/fileProgress":
                    td = msg["params"]["textDocument"]
                    self.progress[td["uri"]] = msg["params"]["processing"]
                    self.versions[td["uri"]] = td.get("version", 0)
                elif "id" in msg and "method" not in msg:
                    self.responses[msg["id"]] = msg
                self.lock.notify_all()

    def send(self, method, params, request=False):
        msg = {"jsonrpc": "2.0", "method": method, "params": params}
        if request:
            self.next_id += 1
            msg["id"] = self.next_id
        body = json.dumps(msg).encode()
        self.p.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
        self.p.stdin.flush()
        return msg.get("id")

    def wait_done(self, uri, version, timeout=600):
        deadline = time.monotonic() + timeout
        with self.lock:
            while not (self.versions.get(uri) == version and self.progress.get(uri) == []):
                if not self.lock.wait(timeout=deadline - time.monotonic()):
                    raise TimeoutError(uri)
            return list(self.diags.get(uri, []))


def summarize(diags):
    sev = {1: "error", 2: "warning", 3: "info", 4: "hint"}
    counts = {}
    for d in diags:
        counts[sev.get(d.get("severity"), "?")] = counts.get(sev.get(d.get("severity"), "?"), 0) + 1
    return counts


def main():
    root = Path.cwd()
    rel = sys.argv[1]
    path = (root / rel).resolve()
    uri = path.as_uri()
    text = path.read_text()
    lsp = Lsp(root)
    t = time.monotonic()
    rid = lsp.send("initialize", {"processId": None, "rootUri": root.as_uri(), "capabilities": {}}, request=True)
    with lsp.lock:
        while rid not in lsp.responses:
            lsp.lock.wait()
    lsp.send("initialized", {})
    print(f"initialize {time.monotonic() - t:.2f}s", flush=True)

    t = time.monotonic()
    lsp.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}})
    d = lsp.wait_done(uri, 1)
    print(f"open (import + full elab) {time.monotonic() - t:.2f}s diags={summarize(d)}", flush=True)

    edits = [
        ("append good example", text + "\nexample : (2 : ℕ) + 2 = 4 := by norm_num\n"),
        ("append bad example", text + "\nexample : (2 : ℕ) + 2 = 5 := by norm_num\n"),
        ("restore original", text),
        ("edit near top of body", text.replace("\n/-!", "\nexample : True := trivial\n\n/-!", 1)),
        ("restore original", text),
    ]
    for version, (label, new) in enumerate(edits, start=2):
        t = time.monotonic()
        lsp.send(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": new}]},
        )
        d = lsp.wait_done(uri, version)
        errs = [x["message"].splitlines()[0][:100] for x in d if x.get("severity") == 1][:2]
        print(f"{label:28s} {time.monotonic() - t:7.2f}s diags={summarize(d)} {errs}", flush=True)
    lsp.p.kill()


if __name__ == "__main__":
    main()
