#!/usr/bin/env python3
"""Deterministic Pre-Push & CI Quality Gate for solved-conjectures.

Zero external dependencies (Python 3 standard library only).

Hard-fails (exit 1) on:
  1. Lean soundness / kernel-bypass tokens in .lean files under solves/ and
     dual-kernel-palomar/, after stripping nested block comments and line comments:
       sorry, sorryAx, admit, axiom, native_decide, unsafe,
       @[implemented_by ...], @[extern ...]
  2. Suspicious vacuous-predicate helpers in the same Lean sources:
       := fun ... => True
  3. OPSEC leaks across solves/, dual-kernel-palomar/, README.md, llms.txt:
       /Users/, /home/, internal node hostnames, AI vendor/model names
  4. LOC vanity headlines in README.md or llms.txt:
       e.g. "113,981 ... LOC"
  5. Dual-kernel Palomar contract: every dual-kernel-palomar/*/Challenge.lean
     must exist and stay concise (<= 60 lines).

Non-blocking warnings:
  - Any solves/**/*.lean file exceeding 2,000 lines without importing a shared
    *Engine module.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
from dataclasses import dataclass
from itertools import chain
from typing import Iterable, List, Tuple

MAX_CHALLENGE_LINES = 60
MONOLITH_WARN_LINES = 2000

SKIP_DIRS = {".git", ".lake", "__pycache__", "node_modules"}
BINARY_SUFFIXES = {
    ".gz",
    ".zip",
    ".tar",
    ".bz2",
    ".xz",
    ".png",
    ".jpg",
    ".jpeg",
    ".gif",
    ".webp",
    ".pdf",
    ".olean",
    ".ilean",
    ".c",
    ".o",
    ".a",
    ".so",
    ".dylib",
    ".bin",
    ".wasm",
}


@dataclass(frozen=True)
class Finding:
    category: str
    rule: str
    path: str
    line: int
    detail: str


def strip_lean_comments(source: str) -> str:
    """Strip Lean 4 nested block comments (/- ... -/) and line comments (-- ...).

    Preserves all newline characters so line numbers in the stripped text match
    the original source 1-to-1. Respects double-quoted string literals so comment
    delimiters inside strings do not corrupt lexer state.
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(ch)
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_string = False
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1

    return "".join(out)


def is_binary_file(path: pathlib.Path) -> bool:
    if path.suffix.lower() in BINARY_SUFFIXES:
        return True
    try:
        with path.open("rb") as fh:
            chunk = fh.read(4096)
        return b"\x00" in chunk
    except OSError:
        return True


def iter_files(base: pathlib.Path) -> Iterable[pathlib.Path]:
    if not base.exists():
        return
    for path in sorted(base.rglob("*")):
        if any(part in SKIP_DIRS for part in path.parts):
            continue
        if path.is_file():
            yield path


def line_number_at(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def line_snippet(lines: List[str], lineno: int, max_len: int = 120) -> str:
    if 1 <= lineno <= len(lines):
        snippet = lines[lineno - 1].strip()
        if len(snippet) > max_len:
            return snippet[: max_len - 3] + "..."
        return snippet
    return ""


LEAN_FORBIDDEN_RULES: List[Tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:(?:private|protected)\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    (
        "unsafe",
        re.compile(r"^\s*(?:(?:private|protected|partial)\s+)?unsafe\b", re.MULTILINE),
    ),
    ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("vacuous_predicate", re.compile(r":=\s*fun\b[^\n]*=>\s*True\b")),
]

ENGINE_IMPORT_RE = re.compile(r"^\s*import\s+[^\n]*Engine\b", re.MULTILINE)

OPSEC_RULES: List[Tuple[str, re.Pattern[str]]] = [
    ("abs_home_path", re.compile(r"(?:/Users/|/home/)")),
    (
        "node_hostname_berr",
        re.compile(r"\b(?:gus_berr|mama_berr|dj_berr|lab_berr|rex_berr|[a-z0-9_-]+_berr)\b", re.IGNORECASE),
    ),
    (
        "node_hostname_qualified",
        re.compile(
            r"(?:@|\b(?:ssh|scp|rsync)\s+)(?:gus|mama|lab|rex|dj)\b"
            r"|\b(?:gus|mama|lab|rex|dj)(?::(?:/|~)|\.(?:local|ts\.net|internal|lan)\b)"
            r"|\b(?:node\s+(?:gus|mama|lab|rex)|(?:gus|mama|lab|rex)\s+node)\b",
            re.IGNORECASE,
        ),
    ),
    ("node_hostname_bare", re.compile(r"\b(?:lab|rex)\b")),
    (
        "ai_vendor_or_model",
        re.compile(r"\b(?:anthropic|claude|openai|codex|gemini)\b|\bgpt-", re.IGNORECASE),
    ),
]

LOC_VANITY_RE = re.compile(r"\b\d{2,3},\d{3}\s+[^\n]*\bLOC\b", re.IGNORECASE)


def check_lean_sources(root: pathlib.Path) -> Tuple[int, List[Finding], List[Finding]]:
    solves_dir = root / "solves"
    failures: List[Finding] = []
    warnings: List[Finding] = []
    scanned = 0

    for path in chain(iter_files(solves_dir), iter_files(root / "dual-kernel-palomar")):
        if path.suffix != ".lean":
            continue
        scanned += 1
        rel = str(path.relative_to(root))
        raw = path.read_text(encoding="utf-8", errors="replace")
        stripped = strip_lean_comments(raw)
        stripped_lines = stripped.splitlines()

        for rule_name, pattern in LEAN_FORBIDDEN_RULES:
            for match in pattern.finditer(stripped):
                lineno = line_number_at(stripped, match.start())
                failures.append(
                    Finding(
                        category="LEAN",
                        rule=rule_name,
                        path=rel,
                        line=lineno,
                        detail=line_snippet(stripped_lines, lineno),
                    )
                )

        total_lines = len(raw.splitlines())
        if (
            total_lines > MONOLITH_WARN_LINES
            and path.is_relative_to(solves_dir)
            and not ENGINE_IMPORT_RE.search(stripped)
        ):
            warnings.append(
                Finding(
                    category="SIZE",
                    rule="monolith_without_engine",
                    path=rel,
                    line=1,
                    detail=(
                        f"{total_lines:,} lines (> {MONOLITH_WARN_LINES:,}) "
                        "without importing a shared *Engine module"
                    ),
                )
            )

    return scanned, failures, warnings


def check_opsec(root: pathlib.Path) -> Tuple[int, List[Finding]]:
    failures: List[Finding] = []
    targets: List[pathlib.Path] = []

    for subdir in ("solves", "dual-kernel-palomar"):
        for path in iter_files(root / subdir):
            if not is_binary_file(path):
                targets.append(path)

    for top_file in ("README.md", "llms.txt"):
        candidate = root / top_file
        if candidate.is_file():
            targets.append(candidate)

    for path in targets:
        rel = str(path.relative_to(root))
        raw = path.read_text(encoding="utf-8", errors="replace")
        raw_lines = raw.splitlines()
        for rule_name, pattern in OPSEC_RULES:
            for match in pattern.finditer(raw):
                lineno = line_number_at(raw, match.start())
                failures.append(
                    Finding(
                        category="OPSEC",
                        rule=rule_name,
                        path=rel,
                        line=lineno,
                        detail=f"matched '{match.group(0)}' | {line_snippet(raw_lines, lineno)}",
                    )
                )

    return len(targets), failures


def check_loc_vanity(root: pathlib.Path) -> List[Finding]:
    failures: List[Finding] = []
    for top_file in ("README.md", "llms.txt"):
        path = root / top_file
        if not path.is_file():
            continue
        raw = path.read_text(encoding="utf-8", errors="replace")
        raw_lines = raw.splitlines()
        for match in LOC_VANITY_RE.finditer(raw):
            lineno = line_number_at(raw, match.start())
            failures.append(
                Finding(
                    category="VANITY",
                    rule="loc_vanity_headline",
                    path=top_file,
                    line=lineno,
                    detail=line_snippet(raw_lines, lineno),
                )
            )
    return failures


def check_dual_kernel_challenges(root: pathlib.Path) -> Tuple[List[Tuple[str, int]], List[Finding]]:
    dk_dir = root / "dual-kernel-palomar"
    failures: List[Finding] = []
    verified: List[Tuple[str, int]] = []

    if not dk_dir.is_dir():
        return verified, failures

    bundles = sorted(
        p for p in dk_dir.iterdir() if p.is_dir() and not p.name.startswith(".")
    )
    for bundle in bundles:
        challenge = bundle / "Challenge.lean"
        rel = str(challenge.relative_to(root))
        if not challenge.is_file():
            failures.append(
                Finding(
                    category="PALOMAR",
                    rule="missing_challenge_lean",
                    path=rel,
                    line=0,
                    detail=f"Missing Challenge.lean in dual-kernel bundle '{bundle.name}'",
                )
            )
            continue

        equiv = bundle / "EQUIVALENCE.md"
        if not equiv.is_file():
            failures.append(
                Finding(
                    category="PALOMAR",
                    rule="missing_equivalence_md",
                    path=str(equiv.relative_to(root)),
                    line=0,
                    detail=f"Missing EQUIVALENCE.md in dual-kernel bundle '{bundle.name}'",
                )
            )

        line_count = len(challenge.read_text(encoding="utf-8", errors="replace").splitlines())
        if line_count > MAX_CHALLENGE_LINES:
            failures.append(
                Finding(
                    category="PALOMAR",
                    rule="challenge_too_long",
                    path=rel,
                    line=line_count,
                    detail=f"{line_count} lines exceeds concise limit ({MAX_CHALLENGE_LINES})",
                )
            )
        else:
            verified.append((rel, line_count))

    return verified, failures


def run_gate(root: pathlib.Path) -> int:
    lean_count, lean_failures, warnings = check_lean_sources(root)
    opsec_count, opsec_failures = check_opsec(root)
    vanity_failures = check_loc_vanity(root)
    dk_verified, dk_failures = check_dual_kernel_challenges(root)

    all_failures = lean_failures + opsec_failures + vanity_failures + dk_failures

    print("=" * 72)
    print("Solved Conjectures — Deterministic Math Quality Gate")
    print(f"Root: {root}")
    print("=" * 72)
    print(f"[INFO] Lean files audited (solves + Palomar): {lean_count}")
    print(f"[INFO] Text files audited for OPSEC:          {opsec_count}")
    print(f"[INFO] Dual-kernel Challenge.lean verified:   {len(dk_verified)}")
    for rel, lines in dk_verified:
        print(f"       [PASS] {rel} ({lines}/{MAX_CHALLENGE_LINES} lines)")

    if warnings:
        print("")
        print(f"--- NON-BLOCKING WARNINGS ({len(warnings)}) ---")
        for w in warnings:
            print(f"[WARN][{w.category}:{w.rule}] {w.path}:{w.line}: {w.detail}")

    if all_failures:
        print("")
        print(f"--- HARD FAILURES ({len(all_failures)}) ---")
        for f in all_failures:
            loc = f"{f.path}:{f.line}" if f.line else f.path
            print(f"[FAIL][{f.category}:{f.rule}] {loc}: {f.detail}")
        print("")
        print(f"RESULT: FAIL ({len(all_failures)} blocking finding(s), {len(warnings)} warning(s))")
        return 1

    print("")
    print(f"RESULT: PASS (0 blocking findings, {len(warnings)} non-blocking warning(s))")
    return 0


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run deterministic soundness, dead-code, OPSEC, and quality checks."
    )
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent,
        help="Repository root directory (default: parent of scripts/).",
    )
    args = parser.parse_args(argv)
    return run_gate(args.root.resolve())


if __name__ == "__main__":
    sys.exit(main())
