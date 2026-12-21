"""Public-theorem #print axioms auditor & static forbidden-token checker for ChenPosV2.

Author: nap
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_PROJ = ROOT / "lean_chen_pos_v2"
SRC_DIR = LEAN_PROJ / "ChenPosV2"
AXIOMS_LOG = LEAN_PROJ / "AXIOMS_LOG.txt"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DECL_RE = re.compile(
    r"^(?!\s*private\b)(?:@\[[^\]]*\]\s+)*(?:noncomputable\s+)?(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)"
)
NS_OPEN_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
NS_END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")

FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|sorryAx|GRH|RiemannHypothesis)\b")


def strip_lean_comments_and_strings(text: str) -> list[tuple[int, str]]:
    """Return (line_no, code_only_line) stripping block /- ... -/, line -- ..., and string literals."""
    out: list[tuple[int, str]] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    line_no = 1
    buf: list[str] = []
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append((line_no, "".join(buf)))
                buf = []
                line_no += 1
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append((line_no, "".join(buf)))
                    buf = []
                    line_no += 1
                i += 2
                continue
            if ch == '"':
                in_str = False
            elif ch == "\n":
                out.append((line_no, "".join(buf)))
                buf = []
                line_no += 1
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "\n":
            out.append((line_no, "".join(buf)))
            buf = []
            line_no += 1
            i += 1
            continue
        buf.append(ch)
        i += 1
    if buf:
        out.append((line_no, "".join(buf)))
    return out


def collect_public_theorems() -> tuple[list[tuple[str, str]], dict[str, int]]:
    theorems: list[tuple[str, str]] = []
    per_file: dict[str, int] = {}
    files = sorted(SRC_DIR.glob("*.lean"))
    for fp in files:
        ns_stack: list[str] = []
        raw = fp.read_text(encoding="utf-8")
        # Keep line structure intact while stripping comments for accurate decl matching
        lines = strip_lean_comments_and_strings(raw)
        count = 0
        # Track `section` blocks so `end Foo` pops only matching namespaces
        scope_stack: list[tuple[str, str]] = []  # ("ns"|"sec", name)
        for _ln, line in lines:
            s = line.strip()
            if not s:
                continue
            m_sec = re.match(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$", s)
            if m_sec:
                scope_stack.append(("sec", m_sec.group(1) or ""))
                continue
            m_ns = NS_OPEN_RE.match(s)
            if m_ns and not s.endswith(" in"):
                parts = m_ns.group(1).split(".")
                scope_stack.append(("ns", m_ns.group(1)))
                ns_stack.extend(parts)
                continue
            m_end = NS_END_RE.match(s)
            if m_end and scope_stack:
                kind, name = scope_stack.pop()
                if kind == "ns":
                    for _ in name.split("."):
                        if ns_stack:
                            ns_stack.pop()
                continue
            # Check declaration line (must start at column 0 in file, or inside namespace)
            if not line.startswith(" ") and not line.startswith("\t"):
                m_dec = DECL_RE.match(line)
                if m_dec:
                    thm = m_dec.group(1)
                    fqn = ".".join(ns_stack + [thm]) if ns_stack else thm
                    theorems.append((fp.name, fqn))
                    count += 1
        per_file[fp.name] = count
    return theorems, per_file


def static_grep() -> tuple[list[str], list[str]]:
    code_hits: list[str] = []
    comment_hits: list[str] = []
    files = sorted(list(SRC_DIR.glob("*.lean")) + [LEAN_PROJ / "ChenPosV2.lean"])
    for fp in files:
        raw = fp.read_text(encoding="utf-8")
        code_lines = dict(strip_lean_comments_and_strings(raw))
        for ln, raw_line in enumerate(raw.splitlines(), start=1):
            c_line = code_lines.get(ln, "")
            if FORBIDDEN_RE.search(c_line):
                code_hits.append(f"{fp.name}:{ln}: {c_line.strip()}")
            elif FORBIDDEN_RE.search(raw_line):
                comment_hits.append(f"{fp.name}:{ln}: {raw_line.strip()}")
    return code_hits, comment_hits


def main() -> int:
    theorems, per_file = collect_public_theorems()
    code_hits, comment_hits = static_grep()

    print(f"Files scanned: {len(per_file)} submodules + ChenPosV2.lean")
    print(f"Public theorem/lemma declarations found: {len(theorems)}")
    print(f"Static forbidden-token CODE hits: {len(code_hits)}")
    for h in code_hits[:30]:
        print("  CODE_HIT:", h)
    print(f"Static forbidden-token COMMENT-ONLY mentions: {len(comment_hits)}")

    # Count total lines
    all_lean = sorted(list(SRC_DIR.glob("*.lean")) + [LEAN_PROJ / "ChenPosV2.lean"])
    total_lines = sum(len(fp.read_text(encoding="utf-8").splitlines()) for fp in all_lean)
    print(f"Total Lean source lines (incl. root): {total_lines}")

    if "--grep-only" in sys.argv:
        return 0 if not code_hits else 1

    tmp_lean = LEAN_PROJ / "_CheckAxioms.lean"
    check_lines = ["import ChenPosV2", ""]
    for _fn, fqn in theorems:
        check_lines.append(f"#print axioms {fqn}")
    tmp_lean.write_text("\n".join(check_lines) + "\n", encoding="utf-8", newline="\n")

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "_CheckAxioms.lean"],
            cwd=str(LEAN_PROJ),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    finally:
        if tmp_lean.exists():
            tmp_lean.unlink()

    stdout_norm = proc.stdout.replace("\r\n", "\n")
    stderr_norm = proc.stderr.replace("\r\n", "\n")
    AXIOMS_LOG.write_text(stdout_norm, encoding="utf-8", newline="\n")

    if proc.returncode != 0:
        print(f"ERROR: lake env lean _CheckAxioms.lean exited {proc.returncode}")
        print(stderr_norm[:2000])
        print(stdout_norm[:2000])
        return proc.returncode

    # Parse every theorem's axiom line
    ax_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_ax_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    seen: list[str] = []
    bad: list[str] = []
    used_axioms: set[str] = set()
    for line in stdout_norm.splitlines():
        s = line.strip()
        if not s:
            continue
        m1 = ax_re.match(s)
        m2 = no_ax_re.match(s)
        if m1:
            thm = m1.group(1)
            axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            seen.append(thm)
            used_axioms |= axs
            extra = axs - ALLOWED_AXIOMS
            if extra:
                bad.append(f"{thm}: disallowed axioms {sorted(extra)}")
        elif m2:
            seen.append(m2.group(1))
        else:
            bad.append(f"UNEXPECTED_LINE: {s}")

    print(f"Axiom lines parsed: {len(seen)} / {len(theorems)}")
    print(f"Distinct axioms used: {sorted(used_axioms)}")
    print(f"Bad/unexpected axiom lines: {len(bad)}")
    for b in bad[:20]:
        print("  BAD:", b)

    # Breakdown by category
    v1_reused = {
        "PatternCore.lean", "PatternSmall.lean", "PatternWH.lean", "PatternUnion.lean",
        "PatternW.lean", "LogBounds.lean", "LogAux.lean", "SelbergG0.lean",
        "AppStripCheck.lean", "EqualDegCore.lean", "EqualDegRow.lean",
    }
    n_reused = sum(v for k, v in per_file.items() if k in v1_reused)
    n_new = sum(v for k, v in per_file.items() if k not in v1_reused)
    print(f"Public thms: {n_reused} reused (11 ChenPos files) + {n_new} new V2 = {n_reused + n_new}")
    if code_hits or bad or len(seen) != len(theorems):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
