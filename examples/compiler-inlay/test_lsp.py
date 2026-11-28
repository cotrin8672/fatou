"""Run the prototype over stdio with an actual bridge demo's exported JSON."""
from pathlib import Path
import copy
import itertools
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FILE = HERE / "fixture.jl"
URI = FILE.as_uri()
binary = str(Path(sys.argv[1]).resolve())
source = FILE.read_bytes().decode("utf-8")
report = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
assert report["source"] == source
assert Path(report["sourcePath"]).resolve() == FILE
assert len(report["hints"]) == 5
extra_reports = [json.loads(Path(x).read_text(encoding="utf-8")) for x in sys.argv[3:]]
assert len(extra_reports) in (0, 3, 4)
assert all(x["sourcePath"] == report["sourcePath"] and x["source"] == source for x in extra_reports)


class Wire:
    def __init__(self, cwd):
        self.p = subprocess.Popen(
            [binary, "--no-config", "lsp"],
            cwd=cwd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        self.ids = itertools.count(1)
        self.refreshes = 0
        self.diagnostic_refreshes = 0
        self.publishes = []
        self.messages = []

    def send(self, **params):
        content = json.dumps({"jsonrpc": "2.0", **params}).encode()
        self.p.stdin.write(f"Content-Length: {len(content)}\r\n\r\n".encode() + content)
        self.p.stdin.flush()

    def request(self, method, params):
        call = next(self.ids)
        self.send(id=call, method=method, params=params)
        while True:
            headers = {}
            while True:
                row = self.p.stdout.readline()
                if not row:
                    raise RuntimeError("Fatou quit before replying")
                if not row.strip():
                    break
                k, v = row.decode().split(":", 1)
                headers[k.lower()] = v.strip()
            reply = json.loads(self.p.stdout.read(int(headers["content-length"])))
            if reply.get("method") == "workspace/inlayHint/refresh":
                self.refreshes += 1
            if reply.get("method") == "workspace/diagnostic/refresh":
                self.diagnostic_refreshes += 1
            if reply.get("method") == "window/showMessage":
                self.messages.append(reply["params"]["message"])
            if reply.get("method") == "textDocument/publishDiagnostics":
                self.publishes.append(reply["params"])
            if "method" in reply and "id" in reply:
                self.send(id=reply["id"], result=[])
            if "method" not in reply and reply.get("id") == call:
                return reply


def run(encoding, pull=True, refresh_key="diagnostic"):
    c = Wire(HERE)
    p = c.p
    try:
        init = c.request(
            "initialize",
            {
                "rootUri": None,
                "capabilities": {
                    "workspace": {"inlayHint": {"refreshSupport": True}, refresh_key: {"refreshSupport": True}},
                    "general": {"positionEncodings": [encoding]},
                    **({"textDocument": {"diagnostic": {}}} if pull else {}),
                },
            },
        )["result"]
        assert init["capabilities"]["positionEncoding"] == encoding
        c.send(method="initialized", params={})

        def opened(ver=1, uri=URI):
            c.send(
                method="textDocument/didOpen",
                params={
                    "textDocument": {
                        "uri": uri,
                        "languageId": "julia",
                        "version": ver,
                        "text": source,
                    },
                },
            )

        def menu(first=0, last=99):
            return c.request(
                "textDocument/inlayHint",
                {
                    "textDocument": {"uri": URI},
                    "range": {
                        "start": {"line": first, "character": 0},
                        "end": {"line": last, "character": 0},
                    },
                },
            )["result"]

        def target(uri=URI):
            return c.request("fatou/compilerHintsTarget", {"uri": uri})["result"]

        def import_(ticket, snapshot=report, uri=URI):
            return c.request(
                "fatou/compilerHintsImport", {"uri": uri, **ticket, "snapshot": snapshot}
            )

        opened()
        assert menu() == []
        assert "error" in c.request("fatou/compilerHintsTarget", {"uri": "untitled:doc"})
        ticket = target()
        assert import_(ticket)["result"] == {"imported": 5}
        assert "error" in import_(ticket), "one-use ticket must not replay"
        result = menu()
        expected = [
            (10, 18, "::Tuple{Int64, Float64, Int64, Float64}"),
            (11, 5, "::Int64"),
            (12, 6 if encoding == "utf-8" else 5, "::Float64"),
            (13, 5, "::Int64"),
            (14, 5, "::Float64"),
        ]
        assert [(h["position"]["line"], h["position"]["character"], h["label"]) for h in result] == expected, result
        assert len(menu(12, 13)) == 1 and menu(40, 50) == []
        assert all(h["kind"] == 1 and "textEdits" not in h and "explicit argument types" in h["tooltip"] for h in result)
        assert c.refreshes >= 1
        wrong_file = HERE / "identical_but_wrong_path.jl"
        opened(uri=wrong_file.as_uri())
        assert "error" in import_(target(wrong_file.as_uri()), uri=wrong_file.as_uri())
        assert len(menu()) == 5
        wrong_src = copy.deepcopy(report)
        wrong_src["source"] += "# unsaved mismatch\n"
        assert "error" in import_(target(), wrong_src)
        split = copy.deepcopy(report)
        split["hints"][1]["endByte"] -= 1
        assert "error" in import_(target(), split), "reject offset inside a UTF-8 character"
        stale = target()
        c.send(
            method="textDocument/didChange",
            params={"textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": source + "# stale\n"}]},
        )
        assert menu() == []
        assert "error" in import_(stale), "edit invalidates pending ticket"
        assert "error" in import_(target()), "new ticket does not excuse old source"
        c.send(method="textDocument/didClose", params={"textDocument": {"uri": URI}})
        opened(ver=1) # same version and bytes, but the old ticket is still invalid.
        assert "error" in import_(ticket)
        assert import_(target())["result"] == {"imported": 5}
        assert len(menu()) == 5
        c.request("fatou/compilerHintsClear", {})
        assert menu() == []
        assert c.refreshes >= 3
        if extra_reports:
            expected_extra = [
                (extra_reports[0], [(17, 39, "::Any"), (18, 8, "::Any")], "did not narrow"),
                (extra_reports[1], [(22, 27, "::Union{}")], "no normal return"),
                (extra_reports[2], [(26, 31, "::Union{Nothing, Int64}")], None),
            ]
            for snapshot, labels, phrase in expected_extra:
                assert import_(target(), snapshot)["result"] == {"imported": len(labels)}
                found = menu()
                assert [(h["position"]["line"], h["position"]["character"], h["label"]) for h in found] == labels, found
                if phrase:
                    assert all(phrase in h["tooltip"] for h in found), found
                else:
                    assert all("did not narrow" not in h["tooltip"] and "no normal return" not in h["tooltip"] for h in found), found
            c.request("fatou/compilerHintsClear", {})
            assert menu() == []
        if len(extra_reports) == 4:
            snapshot = extra_reports[3]
            assert len(snapshot["diagnostics"]) == 1
            raw = snapshot["diagnostics"][0]
            assert raw["kind"] == "runtimeDispatch" and raw["binding"] == ""
            line_text = raw["anchor"]
            line = source.splitlines().index(line_text)
            end_col = len(line_text.encode("utf-8")) if encoding == "utf-8" else len(line_text.encode("utf-16-le")) // 2
            expected_range = {"start": {"line": line, "character": 0}, "end": {"line": line, "character": end_col}}

            def pull_report(previous=None):
                return c.request("textDocument/diagnostic", {
                    "textDocument": {"uri": URI},
                    **({"previousResultId": previous} if previous is not None else {}),
                })["result"]

            def compiler_diags(items):
                return [x for x in items if x.get("source") == "Fatou compiler"]

            def pushed(with_warning):
                import time
                for _ in range(50):
                    # A request barrier drains server messages. The analysis
                    # worker may publish ordinary diagnostics asynchronously.
                    c.request("textDocument/inlayHint", {
                        "textDocument": {"uri": URI},
                        "range": {"start": {"line": 0, "character": 0}, "end": {"line": 99, "character": 0}},
                    })
                    here = [x["diagnostics"] for x in c.publishes if x["uri"] == URI]
                    if here and bool(compiler_diags(here[-1])) == with_warning and any(
                        x.get("code") == "unreachable-code" for x in here[-1]
                    ):
                        return here[-1]
                    time.sleep(.02)
                raise AssertionError(here[-4:])

            baseline = pull_report() if pull else pushed(False)
            bad = copy.deepcopy(snapshot)
            bad["diagnostics"][0]["startByte"] += 1
            assert "error" in import_(target(), bad)
            bad = copy.deepcopy(snapshot)
            bad["diagnostics"] *= 257
            assert "error" in import_(target(), bad)
            assert import_(target(), snapshot)["result"] == {"imported": len(snapshot["hints"])}
            assert any(h["label"] == "::Any" for h in menu())
            if pull:
                active = pull_report(baseline["resultId"])
                assert active["kind"] == "full" and active["resultId"] != baseline["resultId"]
                assert pull_report(active["resultId"]) == {"kind": "unchanged", "resultId": active["resultId"]}
                rows = active["items"]
                assert c.diagnostic_refreshes > 0
            else:
                rows = pushed(True)
                assert c.diagnostic_refreshes == 0
            assert any(x.get("code") == "unreachable-code" for x in rows)
            [warning] = compiler_diags(rows)
            assert warning["code"] == "runtime-dispatch" and warning["severity"] == 2
            assert warning["range"] == expected_range, (encoding, warning)
            assert "fatou.explainCompilerPerformance" in init["capabilities"]["executeCommandProvider"]["commands"]
            actions = c.request("textDocument/codeAction", {
                "textDocument": {"uri": URI}, "range": warning["range"],
                "context": {"diagnostics": [warning], "only": ["quickfix"]},
            })["result"]
            [action] = [a for a in actions if a.get("command", {}).get("command") == "fatou.explainCompilerPerformance"]
            assert "edit" not in action and action["diagnostics"] == [warning]
            cmd = action["command"]
            command = {"command": cmd["command"], "arguments": cmd["arguments"]}
            assert "result" in c.request("workspace/executeCommand", command)
            assert "@code_warntype" in c.messages[-1] and "Vector{Any}" in c.messages[-1]
            assert "𐐀" in c.messages[-1] and "not proven call inputs" in c.messages[-1]
            elsewhere = c.request("textDocument/codeAction", {
                "textDocument": {"uri": URI},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}},
                "context": {"diagnostics": [warning], "only": ["quickfix"]},
            })["result"]
            assert not any(a.get("command", {}).get("command") == cmd["command"] for a in elsewhere or [])

            c.send(method="textDocument/didSave", params={"textDocument": {"uri": URI}})
            assert not compiler_diags(pull_report()["items"] if pull else pushed(False))
            assert "error" in c.request("workspace/executeCommand", command), "a saved version invalidates old actions"
            assert import_(target(), snapshot)["result"] == {"imported": len(snapshot["hints"])}
            assert compiler_diags(pull_report()["items"] if pull else pushed(True))
            c.request("fatou/compilerHintsClear", {})
            assert not compiler_diags(pull_report()["items"] if pull else pushed(False))
            assert import_(target(), snapshot)["result"] == {"imported": len(snapshot["hints"])}
            assert compiler_diags(pull_report()["items"] if pull else pushed(True))
            c.send(method="textDocument/didChange", params={
                "textDocument": {"uri": URI, "version": 2},
                "contentChanges": [{"text": source + "# edit\n"}],
            })
            assert not compiler_diags(pull_report()["items"] if pull else pushed(False))
        c.request("shutdown", None)
        c.send(method="exit")
        p.wait(timeout=3)
        print(json.dumps({"encoding": encoding, "pull": pull, "verified": len(result), "extra_inferred": 4 if extra_reports else 0, "refreshes": c.refreshes}))
    finally:
        if p.poll() is None:
            p.kill()
            p.wait()


for enc in ("utf-8", "utf-16"):
    run(enc)
    if len(extra_reports) == 4:
        run(enc, pull=False)
        run(enc, refresh_key="diagnostics")
