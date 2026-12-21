#!/usr/bin/env python3
"""Wave C1-6 audit for the NapNewTheorems Lean project (Author: nap).

Pure Python 3 stdlib. Run from anywhere:

    py -3 -B scripts/audit_axioms_and_grep.py

Steps (all serial, one Lean process at a time):
  1. `lake build` in lean_nap_new_theorems/ (must exit 0);
  2. `lake env lean AxiomsDump.lean` (genuine `#print axioms` on every public declaration of the
     library; must exit 0); soft-wrapped output lines are re-joined, nothing else is changed;
  3. forbidden-token scan of every .lean source of the project (raw text, and code with
     comments and string literals stripped);
  4. import whitelist (only `Mathlib.*` and `NapNewTheorems.*`);
  5. encoding scan (UTF-8, no BOM, LF only, trailing newline) and a generic PII scan
     (e-mail addresses, home directories, drive-letter paths) of all text deliverables;
  6. writes AXIOMS_LOG.txt next to the project and exits non-zero on any failure.
"""
from __future__ import annotations

import io
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROJ = ROOT / "lean_nap_new_theorems"
LOG = ROOT / "AXIOMS_LOG.txt"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = [
    "sorry", "admit", "axiom", "unsafe", "native_decide", "ofReduceBool", "reduceBool",
    "sorryAx", "trustCompiler", "implemented_by", "RH", "GRH", "RiemannHypothesis",
]
FORBIDDEN_RE = re.compile(r"(?<![A-Za-z0-9_'.])(" + "|".join(FORBIDDEN) + r")(?![A-Za-z0-9_'])")
IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(\S+)\s*$", re.M)
PII_PATTERNS = [
    ("e-mail address", re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("home directory", re.compile(r"(?i)(?:[\\/]Users[\\/]|[\\/]home[\\/])[A-Za-z0-9._-]+")),
    ("drive-letter path", re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:[\\/][A-Za-z0-9._-]+")),
]


def strip_comments_and_strings(src: str) -> str:
    """Remove Lean line comments, nested block comments and string literals."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def run(cmd: list[str]) -> tuple[int, str]:
    proc = subprocess.run(cmd, cwd=PROJ, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return proc.returncode, proc.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")


def rejoin(text: str) -> list[str]:
    """Re-join soft-wrapped `#print axioms` lines (continuation lines start with a space)."""
    lines: list[str] = []
    for line in text.split("\n"):
        if line.startswith(" ") and lines:
            lines[-1] = lines[-1].rstrip() + " " + line.strip()
        elif line.strip():
            lines.append(line.rstrip())
    return lines


def main() -> int:
    failures: list[str] = []
    out: list[str] = []
    toolchain = (PROJ / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads((PROJ / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_rev = next((p.get("rev", "?") for p in manifest.get("packages", [])
                        if p.get("name") == "mathlib"), "?")

    # 1. lake build
    rc_build, build_out = run(["lake", "build"])
    build_tail = [l for l in build_out.split("\n") if l.strip()][-1:] or ["<no output>"]
    build_warnings = len(re.findall(r"(?m)^(?:warning|error)\b|: (?:warning|error)[:(]", build_out))
    if rc_build != 0:
        failures.append(f"lake build exit code {rc_build}")
    if build_warnings:
        failures.append(f"lake build reported {build_warnings} warning/error line(s)")

    # 2. #print axioms
    rc_ax, ax_out = run(["lake", "env", "lean", "AxiomsDump.lean"])
    ax_lines = rejoin(ax_out)
    if rc_ax != 0:
        failures.append(f"AxiomsDump exit code {rc_ax}")
    dep_re = re.compile(r"^'(?P<name>[^']+(?:'[^ ]*)*)' depends on axioms: \[(?P<axs>[^\]]*)\]$")
    nodep_re = re.compile(r"^'(?P<name>.+)' does not depend on any axioms$")
    decls: dict[str, list[str]] = {}
    summary_line = ""
    other: list[str] = []
    for line in ax_lines:
        m = dep_re.match(line)
        if m:
            decls[m.group("name")] = [a.strip() for a in m.group("axs").split(",") if a.strip()]
            continue
        m = nodep_re.match(line)
        if m:
            decls[m.group("name")] = []
            continue
        if line.startswith("NapNewTheorems axiom audit:"):
            summary_line = line
            continue
        other.append(line)
    union = sorted({a for axs in decls.values() for a in axs})
    offenders = {n: axs for n, axs in decls.items() if not set(axs) <= ALLOWED_AXIOMS}
    if offenders:
        failures.append(f"{len(offenders)} declaration(s) use non-standard axioms")
    if not decls:
        failures.append("no `#print axioms` output parsed")
    if not summary_line:
        failures.append("missing Lean-side summary line")
    if other:
        failures.append(f"{len(other)} unexpected line(s) in the Lean output")
    m = re.search(r"(\d+) public declarations \((\d+) theorems, (\d+) definitions\)", summary_line)
    if m and int(m.group(1)) != len(decls):
        failures.append("declaration count mismatch between Lean summary and parsed lines")

    # 3./4. forbidden tokens and imports
    lean_files = sorted(p for p in PROJ.rglob("*.lean") if ".lake" not in p.parts)
    lib_files = [p for p in lean_files if p.name != "AxiomsDump.lean"]
    token_rows: list[str] = []
    imports: set[str] = set()
    for p in lean_files:
        src = p.read_text(encoding="utf-8")
        raw_hits = FORBIDDEN_RE.findall(src)
        code_hits = FORBIDDEN_RE.findall(strip_comments_and_strings(src))
        rel = p.relative_to(PROJ).as_posix()
        token_rows.append(f"{rel}: raw={len(raw_hits)} code={len(code_hits)}")
        is_lib = p in lib_files
        if code_hits:
            failures.append(f"forbidden token(s) in code of {rel}: {sorted(set(code_hits))}")
        if is_lib and raw_hits:
            failures.append(f"forbidden token(s) in text of {rel}: {sorted(set(raw_hits))}")
        if is_lib:
            for imp in IMPORT_RE.findall(strip_comments_and_strings(src)):
                imports.add(imp)
                if not (imp.startswith("Mathlib.") or imp.startswith("NapNewTheorems.")):
                    failures.append(f"non-whitelisted import in {rel}: {imp}")
    bad_imports = sorted(i for i in imports if re.search(r"(?i)riemann|GRH|\bRH\b", i))
    if bad_imports:
        failures.append(f"RH/GRH-related import(s): {bad_imports}")

    # 5. encoding + PII of text deliverables
    text_files = list(lean_files)
    for name in ["lakefile.toml", "lean-toolchain", "lake-manifest.json", ".gitignore"]:
        if (PROJ / name).exists():
            text_files.append(PROJ / name)
    text_files += sorted(p for p in ROOT.glob("*.md"))
    text_files += sorted(p for p in (ROOT / "scripts").glob("*.py"))
    enc_rows: list[str] = []
    for p in text_files:
        data = p.read_bytes()
        rel = p.relative_to(ROOT).as_posix()
        problems = []
        if data.startswith(b"\xef\xbb\xbf"):
            problems.append("BOM")
        if b"\r" in data:
            problems.append("CR")
        if data and not data.endswith(b"\n"):
            problems.append("no trailing newline")
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            problems.append("not UTF-8")
            text = ""
        for label, rx in PII_PATTERNS:
            if p.suffix == ".py" and p.name == Path(__file__).name:
                break
            hits = [h for h in rx.findall(text) if not h.lower().startswith("git@")]
            if hits:
                problems.append(f"{label} x{len(hits)}")
        enc_rows.append(f"{rel}: {'OK' if not problems else ', '.join(problems)}")
        if problems:
            failures.append(f"{rel}: {', '.join(problems)}")

    # 6. write the log
    out.append("# AXIOMS_LOG -- NapNewTheorems (Wave C1-6), Author: nap")
    out.append(f"# toolchain: {toolchain}")
    out.append(f"# mathlib rev: {mathlib_rev}")
    out.append(f"# lake build: exit code {rc_build}; {build_tail[0].strip()}; "
               f"warning/error lines: {build_warnings}")
    out.append(f"# lake env lean AxiomsDump.lean: exit code {rc_ax}")
    out.append("# Generated by scripts/audit_axioms_and_grep.py. The section below is the genuine")
    out.append("# `#print axioms` output for every public declaration of the library (theorems and")
    out.append("# definitions, sorted by name); soft-wrapped lines were re-joined, nothing else changed.")
    out.append("")
    out.append("== #print axioms ==")
    out.extend(l for l in ax_lines if l != summary_line)
    out.append("")
    out.append("== summary ==")
    out.append(summary_line or "<missing Lean summary line>")
    out.append(f"parsed declarations: {len(decls)}")
    out.append(f"axioms used (union over all declarations): [{', '.join(union)}]")
    out.append(f"declarations using anything outside [propext, Classical.choice, Quot.sound]: "
               f"{len(offenders)}")
    for n, axs in sorted(offenders.items()):
        out.append(f"  OFFENDER {n}: {axs}")
    out.append("")
    out.append("== forbidden-token scan (whole words: " + ", ".join(FORBIDDEN) + ") ==")
    out.append("raw = hits in the raw file text; code = hits after stripping comments and strings")
    out.extend(token_rows)
    out.append(f"library files scanned: {len(lib_files)}; "
               f"library raw hits: {sum(int(r.split('raw=')[1].split()[0]) for r in token_rows if not r.startswith('AxiomsDump.lean'))}; "
               f"code hits (all files): {sum(int(r.split('code=')[1]) for r in token_rows)}")
    out.append("")
    out.append("== imports of the library ==")
    out.append(f"distinct imports: {len(imports)} "
               f"(Mathlib: {sum(1 for i in imports if i.startswith('Mathlib.'))}, "
               f"NapNewTheorems: {sum(1 for i in imports if i.startswith('NapNewTheorems.'))}, "
               f"other: {sum(1 for i in imports if not i.startswith(('Mathlib.', 'NapNewTheorems.')))})")
    out.append(f"RH/GRH-related imports: {len(bad_imports)}")
    out.append("")
    out.append("== encoding (UTF-8, no BOM, LF, trailing newline) and PII scan ==")
    out.extend(enc_rows)
    out.append("")
    out.append("== verdict ==")
    if failures:
        out.append("FAIL")
        out.extend(f"  - {f}" for f in failures)
    else:
        out.append("PASS")
    with io.open(LOG, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out) + "\n")
    print("\n".join(out[-(3 + len(failures)):]))
    print(f"declarations: {len(decls)}; log: {LOG.relative_to(ROOT).as_posix()}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
