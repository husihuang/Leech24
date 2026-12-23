"""Rebuild the formalization and check the complete transitive axiom set.

Run from any directory with Python 3.10+ and elan/Lake available.
Only the Python standard library is used by this driver. This command
does not run any of the manuscript's separate numerical verifiers.
"""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ)
ENV.setdefault("LEAN_NUM_THREADS", "1")


def source_check():
    sources = {p.stem: p for p in (ROOT / "Leech24").glob("*.lean")}
    sources[""] = ROOT / "Leech24.lean"
    remaining = [""]
    seen = set()
    while remaining:
        name = remaining.pop()
        if name in seen:
            continue
        if name not in sources:
            raise RuntimeError("Missing source module " + name)
        seen.add(name)
        text = sources[name].read_text(encoding="utf8")
        remaining.extend(re.findall(r"^import Leech24\.(\w+)\s*$", text, re.M))
    missing = sorted(set(sources) - seen)
    if missing:
        raise RuntimeError("Unimported modules: " + ", ".join(missing))
    print(f"All {len(sources)-1} project source modules are reachable.", flush=True)
    return len(sources)


def execute(args):
    print("+ " + " ".join(args), flush=True)
    start = time.monotonic()
    with subprocess.Popen(args, cwd=ROOT, env=ENV, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf8",
                          errors="replace") as proc:
        chunks = []
        for line in proc.stdout:
            print(line, end="", flush=True)
            chunks.append(line)
        if proc.wait() != 0:
            raise SystemExit(proc.returncode)
    print(f"Elapsed {time.monotonic() - start:.2f} s", flush=True)
    return "".join(chunks)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="also replay all project declarations with the Lean kernel")
    args = parser.parse_args()
    count = source_check()
    execute(["lake", "env", "lean", "--version"])
    execute(["lake", "build", "Leech24"])
    audit = execute(["lake", "env", "lean", "Audit.lean"])
    if f"Leech24 audit passed. Modules {count}," not in audit:
        raise SystemExit("The project graph and the imported module count disagree.")
    print("Build, reachability and axiom audit all passed.", flush=True)
    if args.replay:
        replay = execute(["lake", "env", "lean", "-s", "131072", "--run",
                          "Replay.lean", "Leech24"])
        if f"Kernel replay passed. Modules {count}," not in replay:
            raise SystemExit("The project graph and the replayed module count disagree.")
        print("Additional kernel replay passed.", flush=True)
