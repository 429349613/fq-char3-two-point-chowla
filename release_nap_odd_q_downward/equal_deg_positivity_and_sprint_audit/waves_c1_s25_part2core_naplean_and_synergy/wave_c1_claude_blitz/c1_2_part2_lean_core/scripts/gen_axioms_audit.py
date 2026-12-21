# -*- coding: utf-8 -*-
"""Axioms audit and source hygiene for the Part2Core Lean project (Author: nap).

Usage (from anywhere):
    py -3 -B -I scripts/gen_axioms_audit.py gen    <lean_project_dir>
        writes <lean_project_dir>/AxiomsAudit.lean with one `#print axioms` per declaration
    py -3 -B -I scripts/gen_axioms_audit.py check  <lean_project_dir> <raw_lean_output> <log_out>
        parses the output of `lake env lean AxiomsAudit.lean`, checks every declaration
        against the allowed axiom set and writes the audit log
    py -3 -B -I scripts/gen_axioms_audit.py hygiene <lean_project_dir>
        comment-stripped scan of the sources for forbidden tokens, import whitelist,
        file / declaration length limits, encoding (UTF-8 without BOM, LF only)

Pure standard library.  Exit code 0 iff everything passes.
"""
import os
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:({\[]+)")
FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\baxiom\b", r"\bunsafe\b",
             r"\bFloat\b", r"\bimplemented_by\b", r"\bextern\b", r"\bopaque\b",
             r"\bRiemannHypothesis\b", r"\bGRH\b", r"\bDirichletGRH\b", r"\bpartial\s+def\b",
             r"\bdebug_assert\b", r"\breduceBool\b", r"\bofReduceBool\b", r"\bsorryAx\b"]
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)")
MAX_FILE_LINES = 450
MAX_DECL_LINES = 160


def lean_files(root):
    out = [os.path.join(root, "Part2Core.lean")]
    d = os.path.join(root, "Part2Core")
    for name in sorted(os.listdir(d)):
        if name.endswith(".lean"):
            out.append(os.path.join(d, name))
    return out


def strip_comments(text):
    """Remove nested block comments (including doc comments) and line comments."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def declarations(path):
    """(name, first_line, n_lines) for every top-level declaration, comments stripped."""
    lines = strip_comments(open(path, encoding="utf-8").read()).split("\n")
    starts = []
    for k, line in enumerate(lines):
        m = DECL_RE.match(line)
        if m:
            starts.append((k, m.group(2)))
    res = []
    for idx, (k, name) in enumerate(starts):
        end = starts[idx + 1][0] if idx + 1 < len(starts) else len(lines)
        while end > k and (lines[end - 1].strip() == "" or
                           re.match(r"^(end|section|namespace|variable|open|omit|@\[)", lines[end - 1].strip())):
            end -= 1
        res.append((name, k + 1, end - k))
    return res


def cmd_gen(root):
    names = []
    for path in lean_files(root)[1:]:
        for name, _, _ in declarations(path):
            names.append("Part2Core." + name)
    assert len(names) == len(set(names)), "duplicate declaration names"
    body = ["import Part2Core", "",
            "/-! Axioms audit of every declaration of the project (Author: nap, generated). -/", ""]
    body += ["#print axioms %s" % n for n in names]
    with open(os.path.join(root, "AxiomsAudit.lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(body) + "\n")
    print("generated AxiomsAudit.lean with %d declarations" % len(names))
    return 0


def cmd_check(root, raw_path, log_path):
    expected = []
    for path in lean_files(root)[1:]:
        for name, _, _ in declarations(path):
            expected.append("Part2Core." + name)
    raw = open(raw_path, encoding="utf-8").read().replace("\r\n", "\n")
    flat = re.sub(r"\n\s+", " ", raw)
    found, bad, used = {}, [], set()
    for line in flat.split("\n"):
        m = re.match(r"^'(.+)' depends on axioms: \[(.*)\]\s*$", line)
        if m:
            ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
            found[m.group(1)] = ax
            used.update(ax)
            if not set(ax) <= ALLOWED:
                bad.append((m.group(1), ax))
            continue
        m = re.match(r"^'(.+)' does not depend on any axioms\s*$", line)
        if m:
            found[m.group(1)] = []
    missing = [n for n in expected if n not in found]
    other = [l for l in flat.split("\n") if l.strip() and not l.startswith("'")]
    ok = not bad and not missing and not other
    with open(log_path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("AXIOMS_LOG  Part2Core (Lean v4.36.0, Mathlib fc4f59e5)  Author: nap\n")
        fh.write("command: lake env lean AxiomsAudit.lean   (one `#print axioms` per declaration)\n")
        fh.write("declarations audited: %d / %d expected\n" % (len(found), len(expected)))
        fh.write("allowed axioms: %s\n" % ", ".join(sorted(ALLOWED)))
        fh.write("axioms actually used: %s\n" % (", ".join(sorted(used)) or "(none)"))
        fh.write("declarations with no axioms at all: %d\n" %
                 sum(1 for v in found.values() if not v))
        fh.write("violations: %d   missing: %d   unexpected output lines: %d\n" %
                 (len(bad), len(missing), len(other)))
        fh.write("VERDICT: %s\n" % ("PASS" if ok else "FAIL"))
        fh.write("\n---- raw output ----\n")
        fh.write(flat if flat.endswith("\n") else flat + "\n")
    print("audited=%d expected=%d violations=%d missing=%d other=%d used=%s verdict=%s" %
          (len(found), len(expected), len(bad), len(missing), len(other), sorted(used),
           "PASS" if ok else "FAIL"))
    for item in bad[:10] + missing[:10] + other[:10]:
        print("PROBLEM", item)
    return 0 if ok else 1


def cmd_hygiene(root):
    problems, n_decl, max_decl, max_file = [], 0, (0, ""), (0, "")
    extra = [os.path.join(root, f) for f in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
    for path in lean_files(root) + extra:
        raw = open(path, "rb").read()
        rel = os.path.relpath(path, root)
        if raw.startswith(b"\xef\xbb\xbf"):
            problems.append((rel, "BOM"))
        if b"\r" in raw:
            problems.append((rel, "CR line ending"))
        raw.decode("utf-8")
        if not path.endswith(".lean"):
            continue
        text = raw.decode("utf-8")
        nlines = text.count("\n")
        if nlines > max_file[0]:
            max_file = (nlines, rel)
        if nlines > MAX_FILE_LINES:
            problems.append((rel, "file has %d lines" % nlines))
        code = strip_comments(text)
        for pat in FORBIDDEN:
            for m in re.finditer(pat, code):
                problems.append((rel, "forbidden token %r" % m.group(0)))
        for line in code.split("\n"):
            m = IMPORT_RE.match(line)
            if m and not (m.group(1).startswith("Mathlib.") or m.group(1).startswith("Part2Core.")
                          or m.group(1) == "Part2Core"):
                problems.append((rel, "import outside Mathlib/Part2Core: %s" % m.group(1)))
            if m and re.search(r"Riemann|GRH|LSeries|ZetaFunction|DirichletL", m.group(1)):
                problems.append((rel, "analytic number theory import: %s" % m.group(1)))
        for name, first, length in declarations(path):
            n_decl += 1
            if length > max_decl[0]:
                max_decl = (length, "%s:%s" % (rel, name))
            if length > MAX_DECL_LINES:
                problems.append((rel, "declaration %s has %d lines" % (name, length)))
    print("files=%d declarations=%d longest_file=%s longest_declaration=%s problems=%d" %
          (len(lean_files(root)), n_decl, max_file, max_decl, len(problems)))
    for pr in problems[:40]:
        print("PROBLEM", pr)
    return 0 if not problems else 1


def main():
    mode = sys.argv[1]
    if mode == "gen":
        return cmd_gen(sys.argv[2])
    if mode == "check":
        return cmd_check(sys.argv[2], sys.argv[3], sys.argv[4])
    if mode == "hygiene":
        return cmd_hygiene(sys.argv[2])
    raise SystemExit("unknown mode")


if __name__ == "__main__":
    sys.exit(main())
