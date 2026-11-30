#!/usr/bin/env python3
"""Build from source in a fresh directory and audit every named declaration."""
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip()
PACKAGES = ROOT / ".lake" / "packages"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:(?:private|noncomputable) )*(?:theorem|lemma|def|abbrev) ([\w₀-₉]+)", re.M)
RECEIPT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def audit_module(src, build, lean, env):
    source = src.read_text()
    if re.search(r"\b(?:sorry|admit|axiom)\b", source):
        raise SystemExit(f"Proof placeholder or axiom declaration in {src}")
    declarations = DECL.findall(source)
    names = []
    if declarations:
        namespace, = re.findall(r"^namespace (\w+)$", source, re.M)
        names = [namespace + "." + n for n in declarations]
    # Keep private names accessible by issuing the audit in the declaring module.
    staged = build / src.name
    staged.write_text(source + "\n" + "".join(f"#print axioms {n}\n" for n in names))
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    print(f"Compiling {src.relative_to(ROOT)} with -DwarningAsError=true [sha256 {digest}]", flush=True)
    proc = subprocess.run([*lean, "-DwarningAsError=true", "-o", src.stem + ".olean", src.name],
                          cwd=build, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    receipts = RECEIPT.findall(proc.stdout)
    if len(receipts) != len(names):
        raise SystemExit(f"Incomplete axiom audit for {src.name}")
    used = set()
    for name, (printed, axiom_list) in zip(names, receipts, strict=True):
        if printed != name and not (printed.startswith("_private.") and printed.endswith("." + name)):
            raise SystemExit(f"Expected {name}, received {printed}")
        axioms = {s.strip() for s in axiom_list.split(",") if s.strip()}
        if axioms - ALLOWED:
            raise SystemExit(f"Unexpected axioms in {name}: {axioms - ALLOWED}")
        used.update(axioms)
    print(f"PASS {src.stem}: {len(names)} declarations", flush=True)
    return len(names), used


def verify(build):
    files = {src.stem: src for src in sorted(ROOT.glob("*.lean"))}
    imports = {mod: re.findall(r"^import (\w+)$", src.read_text(), re.M)
               for mod, src in files.items()}
    local = {mod: [dep for dep in deps if dep in files] for mod, deps in imports.items()}
    sources = [files[mod] for mod in TopologicalSorter(local).static_order()]
    libs = sorted(PACKAGES.glob("*/.lake/build/lib/lean"))
    if not any((p / "Mathlib.olean").is_file() for p in libs):
        raise SystemExit(f"Missing Mathlib build under {PACKAGES}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *libs])))
    lean = ["lean", "+" + TOOLCHAIN]
    subprocess.run([*lean, "--version"], check=True)
    used = set()
    audited = 0
    for src in sources:
        count, axioms = audit_module(src, build, lean, env)
        audited += count
        used.update(axioms)
    if used != ALLOWED:
        raise SystemExit(f"Unexpected axiom union: {used}")
    print(f"PASS: {len(sources)} clean modules, {audited} receipts, zero proof placeholders")
    print("Axiom union: " + ", ".join(sorted(used)))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="lew-lab30-audit-") as directory:
        verify(Path(directory))
