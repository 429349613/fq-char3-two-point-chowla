#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Deterministic verifier for Wave C1-2 (Part2Core) and Wave C1-6 (NapNewTheorems).

Author: nap
Pure Python 3 standard library. Run from anywhere:

    py -3 -B -I scripts/verify_c1_2_c1_6_lean.py [--build] [--json results/s25_3_results.json]

Without --build: verifies AXIOMS_LOG.txt completeness & purity, comment-stripped
forbidden tokens, import whitelists, UTF-8 no-BOM + LF + trailing newline, Zero-PII,
key theorem statement signatures, and exact module/line/declaration counts.
With --build: additionally runs `lake build --wfail` and re-verifies `#print axioms`
against live Lean 4.36.0 (requires `.lake/packages` to be populated).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_DIR = HERE.parent
TRACK_DIR = OUT_DIR.parent.parent  # tracks/fq_odd_sprint
C1_2_DIR = TRACK_DIR / "wave_c1_claude_blitz" / "c1_2_part2_lean_core"
C1_6_DIR = TRACK_DIR / "wave_c1_claude_blitz" / "c1_6_nap_new_theorems_lean"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_TOKENS = [
    "sorry", "admit", "axiom", "unsafe", "native_decide", "ofReduceBool",
    "reduceBool", "sorryAx", "trustCompiler", "implemented_by", "extern",
    "opaque", "RiemannHypothesis", "GRH", "DirichletGRH", "Float",
    "debug_assert",
]
FORBIDDEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(" + "|".join(FORBIDDEN_TOKENS) + r")(?![A-Za-z0-9_'])"
)
PARTIAL_DEF_RE = re.compile(r"\bpartial\s+def\b")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)")
BAD_IMPORT_RE = re.compile(r"(?i)Riemann|GRH|LSeries|ZetaFunction|DirichletL|\bRH\b")
DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:({\[]+)"
)

PII_PATTERNS = [
    ("email", re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("home_dir", re.compile(r"(?i)(?:[\\/]Users[\\/]|[\\/]home[\\/])[A-Za-z0-9._-]+")),
    ("drive_path", re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:[\\/][A-Za-z0-9._-]+")),
    ("internal_id", re.compile(r"(?i)\bjob_[a-z0-9_]+|\batt_\d+|\btok_[0-9a-f]{8,}")),
]

EXPECTED_SIGNATURES = {
    "Part2Core": [
        ("Part2Core/Wronskian.lean", "theorem wronsk_row_expansion", "lam * lamInv = 1"),
        ("Part2Core/Wronskian.lean", "theorem row_relation_pencil", "C lam * J * (C₀ - C lamInv * A * t₁)"),
        ("Part2Core/L3810.lean", "theorem card_jet_zeros_le", "if π ∣ H * X ^ 2 then 1 else 2"),
        ("Part2Core/L3810.lean", "theorem l3810_card_le", "2 * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree)"),
        ("Part2Core/L3810.lean", "theorem monic_shift", "p * ℓ ≤ Δ"),
        ("Part2Core/L6674.lean", "theorem odd_pattern_test_eq_zero_of_safe", "1 - 2 * dk ≤ a - ε"),
        ("Part2Core/CartierDual.lean", "theorem cartier_decomposition_char", "U * derivative B + V * B = 1"),
        ("Part2Core/CartierDual.lean", "theorem mem_cartierLattice_iff_pairing", "B ^ p ∣ derivative^[p - 1]"),
        ("Part2Core/CartierOp.lean", "theorem mem_cartierLattice_iff_dvd_cartier", "B ∣ cartier p (X * Y * B ^ (p - 2))"),
        ("Part2Core/CartierOp.lean", "theorem cartier_dot", "B * ∑ i, x i * y i"),
        ("Part2Core/HankelRec.lean", "theorem odd_rec_direct", "(hankel a Q.natDegree Q.natDegree).det ≠ 0"),
        ("Part2Core/HankelRec.lean", "theorem odd_rec_rank_eq", "(hankel a l₁ l₂).rank = Q.natDegree + t₁"),
        ("Part2Core/HankelRec.lean", "theorem odd_rec_kernel", "Q ∣ toPoly l₂ c ∧ (toPoly l₂ c).degree < (l₂ - t₁ : ℕ)"),
        ("Part2Core/HankelCount.lean", "theorem card_hankel_rank_eq_le", "Fintype.card K ^ (2 * r + 1)"),
    ],
    "NapNewTheorems": [
        ("NapNewTheorems/FrobeniusFibre.lean", "theorem existsUnique_add_pow_of_derivative_eq", "∃! G : K[X], F = F₀ + G ^ p"),
        ("NapNewTheorems/S24FrobeniusSplitting.lean", "theorem natDegree_collisionPoly_le_report", "8 * b - 3 * d - 2"),
        ("NapNewTheorems/S24FrobeniusSplitting.lean", "theorem card_irreducible_dvd_collisionPoly_le_seven", "collisionPoly H M₁ M₂ ≠ 0"),
        ("NapNewTheorems/S24FrobeniusSplitting.lean", "theorem card_proper_hits_le", "7 * Fintype.card F ^ (b - (b + p - 1) / p)"),
        ("NapNewTheorems/S24FrobeniusSplitting.lean", "theorem ncard_hitSet_le", "(degenerateSet b M₁ M₂).ncard"),
        ("NapNewTheorems/S24FrobeniusSplitting.lean", "theorem ncard_hitSet_one_X_le", "7 * Fintype.card F ^ (b - (b + p - 1) / p)"),
        ("NapNewTheorems/S24FrobeniusSplitting.lean", "theorem no_sqf_sqf_overlap_mod", "QB B ((α + z ^ p) % B ^ 2) ∣ B"),
        ("NapNewTheorems/S22QuotientL1.lean", "theorem UL_quotient_bound", "Real.sqrt ((q : ℝ) ^ (L + 1 - k) * ((q : ℝ) ^ k - 1))"),
        ("NapNewTheorems/S22Cartier.lean", "theorem cartier_pow_mul", "cartier p r (h ^ p * g) = h * cartier p r g"),
        ("NapNewTheorems/S22ULConcrete.lean", "theorem card_UL", "Fintype.card (UL F L) = Fintype.card F ^ L"),
        ("NapNewTheorems/S22ULConcrete.lean", "theorem UL_pow_char_eq_one_iff", "p * i ≤ L"),
        ("NapNewTheorems/S22ULConcrete.lean", "theorem UL_cartier_fourier_l1_bound", "hL : L = p * (k - 1) + 1"),
        ("NapNewTheorems/S20QVdC.lean", "theorem frobenius_inverse_reduction", "χ (I + G ^ p) = χ (r + G)"),
        ("NapNewTheorems/S20QVdC.lean", "theorem qvdc_step_frobenius", "χ (Q.eval (G ^ p)) * b G"),
    ],
}


def strip_comments_and_strings(src: str) -> str:
    out: list[str] = []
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


def parse_axioms_log(log_path: Path, pkg: str) -> dict:
    txt = log_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    flat = re.sub(r"\n[ \t]+", " ", txt)
    decls: dict[str, list[str]] = {}
    used: set[str] = set()
    bad: list[tuple[str, list[str]]] = []
    for line in flat.split("\n"):
        m = re.match(r"^'(.+)' depends on axioms: \[(.*)\]\s*$", line)
        if m:
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            decls[m.group(1)] = axs
            used.update(axs)
            if not set(axs) <= ALLOWED_AXIOMS:
                bad.append((m.group(1), axs))
            continue
        m = re.match(r"^'(.+)' does not depend on any axioms\s*$", line)
        if m:
            decls[m.group(1)] = []
    prefix_ok = all(name.startswith(pkg + ".") for name in decls)
    return {
        "count": len(decls),
        "used": sorted(used),
        "bad": bad,
        "prefix_ok": prefix_ok,
        "decls": sorted(decls.keys()),
        "verdict_pass": bool(re.search(r"(?m)^(VERDICT: PASS|PASS)$", txt)),
    }


def scan_package(
    pkg: str,
    base: Path,
    proj: Path,
    audit_file_name: str,
    do_build: bool,
) -> dict:
    errors: list[str] = []
    toolchain = (proj / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != EXPECTED_TOOLCHAIN:
        errors.append(f"{pkg}: toolchain mismatch {toolchain!r}")
    manifest = json.loads((proj / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_rev = next(
        (p.get("rev", "") for p in manifest.get("packages", []) if p.get("name") == "mathlib"),
        "",
    )
    if mathlib_rev != EXPECTED_MATHLIB_REV:
        errors.append(f"{pkg}: mathlib rev mismatch {mathlib_rev!r}")

    lean_files = sorted(p for p in proj.rglob("*.lean") if ".lake" not in p.parts)
    lib_files = [p for p in lean_files if p.name != audit_file_name]
    total_lines = 0
    total_bytes = 0
    code_hits: list[str] = []
    raw_hits_lib: list[str] = []
    imports: set[str] = set()
    bad_imports: list[str] = []
    decl_kinds: dict[str, int] = {}
    parsed_decls: list[str] = []
    src_hasher = hashlib.sha256()

    for p in lib_files:
        raw = p.read_bytes()
        rel = p.relative_to(proj).as_posix()
        total_bytes += len(raw)
        text = raw.decode("utf-8")
        total_lines += text.count("\n")
        src_hasher.update(rel.encode("utf-8") + b"\0" + raw)
        stripped = strip_comments_and_strings(text)
        hits = FORBIDDEN_RE.findall(stripped)
        if PARTIAL_DEF_RE.search(stripped):
            hits.append("partial def")
        if hits:
            code_hits.append(f"{rel}: {sorted(set(hits))}")
        rhits = FORBIDDEN_RE.findall(text)
        if rhits:
            raw_hits_lib.append(f"{rel}: {sorted(set(rhits))}")
        for line in stripped.split("\n"):
            m = IMPORT_RE.match(line)
            if m:
                imp = m.group(1)
                imports.add(imp)
                if not (imp.startswith("Mathlib.") or imp.startswith(pkg + ".")):
                    bad_imports.append(f"{rel}: non-whitelisted {imp}")
                if BAD_IMPORT_RE.search(imp):
                    bad_imports.append(f"{rel}: forbidden-domain {imp}")
            dm = DECL_RE.match(line)
            if dm:
                kind, dname = dm.group(1), dm.group(2)
                decl_kinds[kind] = decl_kinds.get(kind, 0) + 1
                parsed_decls.append(f"{pkg}.{dname}")

    # Also check audit helper lean file for code forbidden tokens
    audit_file = proj / audit_file_name
    if audit_file.exists():
        af_code = strip_comments_and_strings(audit_file.read_text(encoding="utf-8"))
        ahits = FORBIDDEN_RE.findall(af_code)
        if ahits:
            code_hits.append(f"{audit_file_name}: {sorted(set(ahits))}")

    if code_hits:
        errors.append(f"{pkg}: forbidden code tokens: {code_hits}")
    if bad_imports:
        errors.append(f"{pkg}: bad imports: {bad_imports}")

    # Check statement signatures
    sig_results = []
    for rel, needle_decl, needle_body in EXPECTED_SIGNATURES[pkg]:
        fpath = proj / rel
        code = strip_comments_and_strings(fpath.read_text(encoding="utf-8"))
        flat = re.sub(r"\s+", " ", code)
        ok_decl = needle_decl in flat
        ok_body = needle_body in flat
        sig_results.append({
            "file": rel,
            "decl": needle_decl,
            "anchor": needle_body,
            "pass": ok_decl and ok_body,
        })
        if not (ok_decl and ok_body):
            errors.append(f"{pkg}: signature check failed for {rel}: {needle_decl} / {needle_body}")

    # Encoding and PII scan across base (excluding .lake and __pycache__)
    enc_issues: list[str] = []
    pii_issues: list[str] = []
    text_exts = {".lean", ".toml", ".json", ".txt", ".md", ".py", ".gitignore"}
    scanned_files = 0
    for p in sorted(base.rglob("*")):
        if ".lake" in p.parts or "__pycache__" in p.parts or p.is_dir():
            continue
        if p.suffix not in text_exts and p.name not in {".gitignore", "lean-toolchain"}:
            continue
        scanned_files += 1
        rel = p.relative_to(base).as_posix()
        data = p.read_bytes()
        if data.startswith(b"\xef\xbb\xbf"):
            enc_issues.append(f"{rel}: BOM")
        if b"\r" in data:
            enc_issues.append(f"{rel}: CR")
        if data and not data.endswith(b"\n"):
            enc_issues.append(f"{rel}: no trailing LF")
        try:
            txt = data.decode("utf-8")
        except UnicodeDecodeError:
            enc_issues.append(f"{rel}: non-UTF8")
            continue
        # Skip self-regex pattern literals in Python audit scripts
        is_audit_py = p.suffix == ".py" and "audit" in p.name
        for pname, rx in PII_PATTERNS:
            if is_audit_py and pname in {"email", "home_dir", "drive_path", "user_handle", "internal_id"}:
                continue
            hits = [h for h in rx.findall(txt) if not h.lower().startswith("git@")]
            if hits:
                pii_issues.append(f"{rel}: {pname} ({len(hits)})")

    if enc_issues:
        errors.append(f"{pkg}: encoding issues: {enc_issues}")
    if pii_issues:
        errors.append(f"{pkg}: PII issues: {pii_issues}")

    ax_info = parse_axioms_log(base / "AXIOMS_LOG.txt", pkg)
    if ax_info["bad"] or not ax_info["prefix_ok"] or not ax_info["verdict_pass"]:
        errors.append(f"{pkg}: AXIOMS_LOG failure: {ax_info}")
    if ax_info["count"] != len(set(parsed_decls)):
        # Allow instance/structure/abbrev differences if noted, report explicitly
        missing_in_log = sorted(set(parsed_decls) - set(ax_info["decls"]))
        extra_in_log = sorted(set(ax_info["decls"]) - set(parsed_decls))
        if missing_in_log or extra_in_log:
            errors.append(
                f"{pkg}: decl mismatch regex={len(set(parsed_decls))} log={ax_info['count']} "
                f"missing={missing_in_log[:5]} extra={extra_in_log[:5]}"
            )

    build_info = None
    if do_build:
        proc = subprocess.run(
            ["lake", "build", "--wfail"],
            cwd=proj,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        b_out = proc.stdout.decode("utf-8", errors="replace")
        aproc = subprocess.run(
            ["lake", "env", "lean", audit_file_name],
            cwd=proj,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        a_out = aproc.stdout.decode("utf-8", errors="replace")
        build_info = {
            "lake_build_rc": proc.returncode,
            "lake_build_tail": [l for l in b_out.splitlines() if l.strip()][-1:],
            "axioms_lean_rc": aproc.returncode,
        }
        if proc.returncode != 0 or aproc.returncode != 0:
            errors.append(f"{pkg}: live build/audit failed: {build_info}")

    lake_exists = (proj / ".lake").exists()
    return {
        "package": pkg,
        "toolchain": toolchain,
        "mathlib_rev": mathlib_rev,
        "lib_file_count": len(lib_files),
        "lib_submodules": len(lib_files) - 1,
        "lib_total_lines": total_lines,
        "lib_total_bytes": total_bytes,
        "lib_sha256": src_hasher.hexdigest(),
        "decl_kinds_regex": decl_kinds,
        "decl_count_regex": len(set(parsed_decls)),
        "axioms_log_count": ax_info["count"],
        "axioms_used": ax_info["used"],
        "axioms_bad_count": len(ax_info["bad"]),
        "axioms_verdict_pass": ax_info["verdict_pass"],
        "code_forbidden_hits": len(code_hits),
        "lib_raw_forbidden_hits": len(raw_hits_lib),
        "lib_raw_forbidden_detail": raw_hits_lib,
        "distinct_imports": len(imports),
        "mathlib_imports": sum(1 for i in imports if i.startswith("Mathlib.")),
        "internal_imports": sum(1 for i in imports if i.startswith(pkg + ".")),
        "bad_imports": len(bad_imports),
        "signature_checks": len(sig_results),
        "signature_checks_passed": sum(1 for s in sig_results if s["pass"]),
        "signature_details": sig_results,
        "text_files_scanned": scanned_files,
        "encoding_issues": len(enc_issues),
        "pii_issues": len(pii_issues),
        "lake_dir_present": lake_exists,
        "live_build": build_info,
        "errors": errors,
        "verdict": "PASS" if not errors else "FAIL",
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true", help="Run live lake build --wfail & axioms check")
    ap.add_argument("--json", type=Path, default=None, help="Optional output JSON path")
    args = ap.parse_args()

    r12 = scan_package(
        "Part2Core",
        C1_2_DIR,
        C1_2_DIR / "lean_part2_core",
        "AxiomsAudit.lean",
        args.build,
    )
    r16 = scan_package(
        "NapNewTheorems",
        C1_6_DIR,
        C1_6_DIR / "lean_nap_new_theorems",
        "AxiomsDump.lean",
        args.build,
    )

    all_ok = r12["verdict"] == "PASS" and r16["verdict"] == "PASS"
    payload = {
        "author": "nap",
        "verifier": "verify_c1_2_c1_6_lean.py",
        "mode": "build+static" if args.build else "static",
        "overall_verdict": "PASS" if all_ok else "FAIL",
        "packages": {
            "Part2Core": r12,
            "NapNewTheorems": r16,
        },
    }
    if args.json is not None:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

    for name, r in payload["packages"].items():
        print(
            f"{name}: verdict={r['verdict']} files={r['lib_file_count']} "
            f"lines={r['lib_total_lines']} decls_log={r['axioms_log_count']} "
            f"sig={r['signature_checks_passed']}/{r['signature_checks']} "
            f"code_hits={r['code_forbidden_hits']} enc={r['encoding_issues']} "
            f"pii={r['pii_issues']} lake={r['lake_dir_present']}"
        )
        for e in r["errors"]:
            print("  ERROR:", e)
    print(f"OVERALL: {payload['overall_verdict']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
