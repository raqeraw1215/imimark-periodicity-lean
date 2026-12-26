"""Clean project build, public-axiom audit, and Lean kernel replay.

Requires Python 3.10+, Git and Lake on PATH. External dependencies and their
compiled cache are retained. The package's own outputs are removed by Lake.
"""

from __future__ import annotations

import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "logs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd: str, log: str | None = None) -> str:
    print("+", " ".join(cmd), flush=True)
    result = subprocess.run(cmd, cwd=ROOT, text=True, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env={**os.environ, "NO_COLOR": "1"})
    body = result.stdout
    if log:
        write(log, "$ " + " ".join(cmd) + "\n" + body + f"\nExit status {result.returncode}\n")
    if result.returncode:
        raise RuntimeError(body[-5000:])
    return body


def write(name: str, body: str) -> None:
    (LOGS / name).write_text(body, encoding="utf-8", newline="\n")


def sources() -> list[Path]:
    return sorted((ROOT / "Misere").glob("*.lean")) + [ROOT / "Misere.lean"]


def theorem_names() -> set[str]:
    result = set()
    for src in sources():
        stack = []
        for line in src.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            if line.startswith("end "):
                stack.pop()
            m = re.match(r"^(?:@\[[^\]]+\] )?theorem ([^ (]+)", line)
            if m:
                result.add(".".join(stack + [m[1]]))
    return result


def audit(report: str) -> str:
    declared = theorem_names()
    checked = set()
    counts = collections.Counter()
    for name, names in re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report
    ):
        deps = set(names.split(", ")) if names else set()
        if deps - ALLOWED:
            raise AssertionError((name, sorted(deps - ALLOWED)))
        if name in checked:
            raise AssertionError(("Duplicate in axiom report", name))
        checked.add(name)
        counts[names or "none"] += 1
    if not declared or checked != declared:
        raise AssertionError(("Axiom audit coverage", sorted(checked ^ declared)))
    lines = [f"All {len(checked)} public theorems covered by #print axioms."]
    lines.extend(f"{v} with dependencies [{k}]" for k, v in sorted(counts.items()))
    return "\n".join(lines)


def main() -> None:
    LOGS.mkdir(exist_ok=True)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    version = run("lake", "env", "lean", "--version").strip()
    if "version " + pin.split(":v")[-1] + "," not in version:
        raise AssertionError((pin, version))
    metadata = [pin, version, run("lake", "--version").strip(), ""]
    for pkg in manifest["packages"]:
        dep = f'.lake/packages/{pkg["name"]}'
        commit = run("git", "-C", dep, "rev-parse", "HEAD").strip()
        if commit != pkg["rev"] or run("git", "-C", dep, "status", "--porcelain",
                                      "--untracked-files=no").strip():
            raise AssertionError(("Dependency revision or tracked files differ", dep))
        metadata.append(f'{pkg["name"]} {commit} (tracked files clean)')
    write("versions.txt", "\n".join(metadata) + "\n")
    # Keep external Mathlib oleans. Every module of the present package is rebuilt.
    run("lake", "clean", "Misere", log="clean.log")
    if list((ROOT / ".lake" / "build").rglob("*.olean")):
        raise AssertionError("A local olean survived the clean step")
    build = run("lake", "build", log="build.log")
    for src in sources():
        if not (ROOT / ".lake/build/lib/lean" / src.relative_to(ROOT).with_suffix(".olean")).is_file():
            raise AssertionError(("Missing package output", src))
    report = run("lake", "env", "lean", "Audit.lean", log="axioms.log")
    review = audit(report)
    replay = run("lake", "env", "lean", "--run", "scripts/Replay.lean", log="replay.log")
    if "Kernel replay passed" not in replay:
        raise AssertionError("Missing replay result")
    if any(re.search(r"(?im)\b(?:warning|error):", stream) for stream in (build, report, replay)):
        raise AssertionError("Inspect diagnostics in logs")
    replayed = set(re.findall(r"^Read (\S+) \(", replay, re.M))
    expected = {".".join(src.relative_to(ROOT).with_suffix("").parts) for src in sources()}
    if replayed != expected:
        raise AssertionError(("Replay coverage", sorted(replayed ^ expected)))
    metadata_paths = ["Audit.lean", "scripts/Replay.lean", "scripts/verify_lean.py",
                      "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    items = sources() + [ROOT / name for name in metadata_paths]
    hashes = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(ROOT).as_posix()
              for p in items]
    write("sources.sha256", "\n".join(hashes) + "\n")
    summary = (f"Clean Lake build passed for {len(sources())} project modules.\n"
               + review + "\n" + replay.strip().splitlines()[-1] + "\n")
    write("verification.txt", summary)
    print(summary, end="")


if __name__ == "__main__":
    main()
