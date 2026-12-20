# SPDX-License-Identifier: Apache-2.0
"""Optional extended check. Missing tools and incomplete reports cannot pass."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake" / "audit"
REQUIRED = ("leanchecker", "leanchecker-paranoid", "leanexport", "con-leche", "con-ron", "nanoda_bin")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    report = OUT / "extended.json"
    rows = []

    def record(state):
        report.write_text(json.dumps({"state": state, "steps": rows}, indent=2) + "\n", encoding="utf-8")

    def run(label, *command, output=None, compatibility=False):
        print(label, flush=True)
        result = subprocess.run(command, cwd=ROOT, stdout=output or subprocess.PIPE, stderr=subprocess.PIPE)
        text = ((result.stdout or b"") + result.stderr).decode("utf-8", errors="replace")
        state = "pass" if result.returncode == 0 else "fail"
        if compatibility and state == "fail" and "incompatible header" in text.lower():
            state = "incompatible"
        rows.append({"step": label, "status": state, "returncode": result.returncode})
        record("incomplete")
        if text:
            print(text, flush=True)
        if state == "fail":
            raise RuntimeError(label + " failed")

    record("incomplete")
    run("build", "lake", "build")
    run("axioms and controls", sys.executable, "-I", "-B", "scripts/audit_claims.py")
    paths = subprocess.check_output(["lake", "env", sys.executable, "-I", "-c",
                                     "import os; print(os.environ['PATH'])"], cwd=ROOT, text=True).strip()
    absent = [cmd for cmd in REQUIRED if not shutil.which(cmd, path=paths)]
    if absent:
        rows.append({"status": "missing", "tools": absent})
        record("incomplete")
        raise RuntimeError("Missing extended tools: " + ", ".join(absent))
    for cmd in ("leanchecker", "leanchecker-paranoid"):
        for module in ("TorusReducible", "Solution"):
            run(cmd + " " + module, "lake", "env", cmd, "--fresh", module)
    if shutil.which("lean4lean", path=paths):
        run("optional lean4lean", "lake", "env", "lean4lean", "--fresh", "Solution", compatibility=True)
    else:
        rows.append({"step": "optional lean4lean", "status": "unavailable"})
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        export = Path(tmp) / "Solution.export"
        with export.open("wb") as stream:
            run("leanexport", "lake", "env", "leanexport", "Solution", output=stream)
        if not export.stat().st_size:
            raise RuntimeError("Empty export")
        for cmd in ("con-leche", "con-ron"):
            run(cmd, "lake", "env", cmd, "--verified", str(export))
        cfg = json.loads((ROOT / "audit_artifacts/nanoda_config.json").read_text(encoding="utf-8"))
        cfg["export_file_path"] = str(export)
        config = Path(tmp) / "nanoda_config.json"
        config.write_text(json.dumps(cfg), encoding="utf-8")
        run("nanoda", "lake", "env", "nanoda_bin", str(config))
    record("required steps passed")
    print("See .lake/audit/extended.json for the individual tool results.")


if __name__ == "__main__":
    main()
