"""
Generate ChenPosV2 Lean 4.36.0 pure-ℕ kernel certificate modules (Author: nap).
Produces:
  - MidV2_<Tag>_C<k>.lean & MidV2_<Tag>Total.lean  (M = 1000, h0 = 0.496, L6674, half-diag)
  - AppStripV2GeomA.lean (shared by p = 3, 5, 7) & AppStripV2GeomB.lean (all_odd)
  - AppStripV2Bounds.lean (exact rational bounds for p = 3, 5, 7, all_odd)
  - MasterClosureV2.lean & ChenPosV2.lean
All certificates use pure-ℕ arithmetic checked by Lean kernel `decide` (ZERO `native_decide`).
"""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean_chen_pos_v2" / "ChenPosV2"
S23_DIR = Path(__file__).resolve().parents[3] / "wave_s23" / "s23_3_positivity_boost_and_chenpos_v2" / "scripts"
sys.path.insert(0, str(S23_DIR))
import exp_s23_3_positivity_boost as s23

L_DEN = 10_000_000
K_UNIT = 10_000
EPS_U = 1_000
E45_U = 4_499_000
OM_NUM = 71
OM_DEN = 125
MM_SCALE = 10**12
LN2_HI_N = 693148  # > 10^6 * ln 2


def dYpN(p_ch: int | None, i: int) -> int:
    au = i * K_UNIT
    bu = (i + 1) * K_UNIT
    if p_ch is not None:
        base = max((L_DEN + au) // 4, (L_DEN + (p_ch - 2) * au) // p_ch)
    else:
        base = (L_DEN + au) // 4
    return min(L_DEN - 2 * bu, base) - EPS_U


def dkN(i: int) -> int:
    return (L_DEN - i * K_UNIT + EPS_U + 1) // 2


def R1N(p_ch: int | None, i: int, j: int) -> int:
    return min((L_DEN - 2 * ((j + 1) * K_UNIT)) // 6, (199 * dYpN(p_ch, i)) // 100)


def dXpN(p_ch: int | None, i: int, j: int) -> int:
    return min(j * K_UNIT, L_DEN - 2 * ((j + 1) * K_UNIT) - 2 * R1N(p_ch, i, j) - 2) - EPS_U


def jN(c_num: int, i: int) -> int:
    au = i * K_UNIT
    bu = (i + 1) * K_UNIT
    cu = c_num * K_UNIT
    if bu <= cu:
        return (cu - au) ** 2 - (cu - bu) ** 2
    if cu <= au:
        return (bu - cu) ** 2 - (au - cu) ** 2
    return (bu - cu) ** 2 + (cu - au) ** 2


def del_rule4(i: int, j: int) -> bool:
    return 6 * L_DEN + EPS_U <= 8 * (i * K_UNIT) + 5 * (j * K_UNIT)


def del_odd_band(i: int, j: int) -> bool:
    return 4 * ((i + 1) * K_UNIT) + EPS_U <= L_DEN + j * K_UNIT


def del_row_mult(p_ch: int | None, i: int, j: int) -> bool:
    return p_ch is not None and p_ch >= 3 and p_ch * ((i + 1) * K_UNIT) + EPS_U <= L_DEN + (p_ch - 2) * (j * K_UNIT)


def del_l6674_interval(p_ch: int | None, i: int, j0: int, j1: int) -> bool:
    ll0 = j0 * K_UNIT
    ee1 = (j1 + 1) * K_UNIT
    dk = dkN(i)
    ok_v = (
        (dk + EPS_U <= ll0)
        or (4 * dk + EPS_U <= L_DEN + ll0)
        or (p_ch is not None and p_ch >= 3 and p_ch * dk + EPS_U <= L_DEN + (p_ch - 2) * ll0)
    )
    return (ee1 <= E45_U) and (dk + 2 * ee1 + EPS_U <= L_DEN) and ok_v


def del_dyp(p_ch: int | None, i: int, j: int) -> bool:
    return (j + 1) * K_UNIT <= dYpN(p_ch, i)


def check_del_interval(p_ch: int | None, i: int, j0: int, j1: int) -> bool:
    return j0 <= j1 and (
        del_rule4(i, j0)
        or del_odd_band(i, j0)
        or del_row_mult(p_ch, i, j0)
        or del_l6674_interval(p_ch, i, j0, j1)
        or del_dyp(p_ch, i, j1)
    )


def rect_deleted(p_ch: int | None, i: int, j: int) -> bool:
    return check_del_interval(p_ch, i, j, j)


def rect_u_ceil(p_ch: int | None, c_num: int, i: int, j: int) -> int:
    au = i * K_UNIT
    one_mb = L_DEN - (i + 1) * K_UNIT
    ll = j * K_UNIT
    dx = dXpN(p_ch, i, j)
    dy = dYpN(p_ch, i)
    r1 = R1N(p_ch, i, j)
    assert dx > 0 and dy > 0 and r1 > 0
    assert 2 * (j + 1) * K_UNIT + 2 * r1 + 2 + EPS_U <= L_DEN
    assert dx + EPS_U <= ll and dx + 2 * (j + 1) * K_UNIT + 2 * r1 + EPS_U < L_DEN
    assert dy + 2 * (i + 1) * K_UNIT < L_DEN
    wt_den = 4 if i == j else 2
    num = (
        jN(c_num, i)
        * jN(c_num, j)
        * max(OM_DEN * dx, OM_NUM * au)
        * max(OM_DEN * dx, OM_NUM * one_mb)
        * max(OM_DEN * dy, OM_NUM * ll)
    )
    den = wt_den * (OM_DEN**3) * au * dx * one_mb * dx * ll * dy * r1
    u = (num * MM_SCALE + den - 1) // den
    assert num * MM_SCALE <= u * den
    return u


def build_row_blocks(p_ch: int | None, c_num: int, i: int) -> tuple[int, list[tuple[str, object]], int, int]:
    cur = 240
    blocks: list[tuple[str, object]] = []
    row_u = 0
    ret_cnt = 0
    l6674_cnt = 0
    for j in range(240, i + 1):
        if del_l6674_interval(p_ch, i, j, j) and not (
            del_rule4(i, j) or del_odd_band(i, j) or del_row_mult(p_ch, i, j)
        ):
            l6674_cnt += 1
    while cur <= i:
        if rect_deleted(p_ch, i, cur):
            j1 = cur
            while j1 + 1 <= i and check_del_interval(p_ch, i, cur, j1 + 1):
                j1 += 1
            blocks.append(("del", j1))
            cur = j1 + 1
        else:
            us = []
            while cur <= i and not rect_deleted(p_ch, i, cur):
                u = rect_u_ceil(p_ch, c_num, i, cur)
                us.append(u)
                row_u += u
                ret_cnt += 1
                cur += 1
            blocks.append(("rets", us))
    assert cur == i + 1
    return row_u, blocks, ret_cnt, l6674_cnt


def fmt_block(b: tuple[str, object]) -> str:
    kind, val = b
    if kind == "del":
        return f"RowBlock.del {val}"
    us: list[int] = val  # type: ignore[assignment]
    return "RowBlock.rets [" + ", ".join(str(x) for x in us) + "]"


def pchar_lean(p_ch: int | None) -> str:
    return f"(some {p_ch})" if p_ch is not None else "none"


def gen_mid_for_tag(tag: str, p_ch: int | None, c_num: int, max_rets_per_chunk: int = 320) -> tuple[int, list[str], int, int]:
    rows_data = []
    tot_ret = 0
    tot_l66 = 0
    for i in range(240, 496):
        ru, blks, rc, lc = build_row_blocks(p_ch, c_num, i)
        rows_data.append((i, ru, blks, rc))
        tot_ret += rc
        tot_l66 += lc

    # Group consecutive rows into chunks of <= max_rets_per_chunk retained rects (max 32 rows)
    chunks = []
    cur_rows = []
    cur_rets = 0
    for item in rows_data:
        if cur_rows and (cur_rets + item[3] > max_rets_per_chunk or len(cur_rows) >= 32):
            chunks.append(cur_rows)
            cur_rows = []
            cur_rets = 0
        cur_rows.append(item)
        cur_rets += item[3]
    if cur_rows:
        chunks.append(cur_rows)

    chunk_mods = []
    chunk_infos = []
    total_u = 0
    for idx, ch in enumerate(chunks):
        lo = ch[0][0]
        hi = ch[-1][0]
        ch_u = sum(x[1] for x in ch)
        total_u += ch_u
        mod_name = f"MidV2{tag}C{idx}"
        chunk_mods.append(mod_name)
        chunk_infos.append((idx, lo, hi, ch_u))
        lines = [
            "import ChenPosV2.MidRectV2Sound",
            "",
            f"/-! # `M × M` V2 Chunk `{tag}` rows `[{lo}, {hi}]` (Author: nap) -/",
            "",
            "namespace ChenPosV2",
            "",
            f"private def rows{tag}C{idx} : List (ℕ × List RowBlock) := [",
        ]
        for r_i, (ri, ru, blks, _rc) in enumerate(ch):
            comma = "," if r_i + 1 < len(ch) else ""
            lines.append(f"  ({ru}, [" + ", ".join(fmt_block(b) for b in blks) + f"]){comma}")
        lines.append("]")
        lines.append("")
        lines.append(
            f"private theorem chk{tag}C{idx} : checkChunk {pchar_lean(p_ch)} {c_num} {lo} {hi} {ch_u} rows{tag}C{idx} = true := by"
        )
        lines.append("  decide")
        lines.append("")
        lines.append(
            f"theorem mid{tag}C{idx}_le : rangeSumQ {pchar_lean(p_ch)} {c_num} {lo} {hi} ≤ ({ch_u} : ℚ) / mmScale :="
        )
        hp_proof = (f"fun _ h => by injection h with hp; subst hp; decide" if p_ch is not None else "fun _ h => by cases h")
        lines.append(
            f"  rangeSumQ_le_of_checkChunk {pchar_lean(p_ch)} ({hp_proof}) {c_num} {lo} {hi} {ch_u} (by decide) rows{tag}C{idx} chk{tag}C{idx}"
        )
        lines.append("")
        lines.append("end ChenPosV2")
        (LEAN_DIR / f"{mod_name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    # Emit MidV2<Tag>Total.lean
    tot_mod = f"MidV2{tag}Total"
    tlines = [f"import ChenPosV2.{m}" for m in chunk_mods]
    tlines += [
        "",
        f"/-! # `M × M` V2 Total Bound `{tag}` (`{tot_ret}` retained, `{tot_l66}` L6674-deleted) (Author: nap) -/",
        "",
        "namespace ChenPosV2",
        "",
        f"theorem midSumQ_{tag}_le : midSumQ {pchar_lean(p_ch)} {c_num} ≤ ({total_u} : ℚ) / mmScale := by",
        "  unfold midSumQ",
    ]
    # Split range [240, 495] sequentially from right to left so leftmost `rangeSumQ` is always the prefix
    for k in range(len(chunk_infos) - 1, 0, -1):
        idx_k, lo_k, _, _ = chunk_infos[k]
        tlines.append(f"  rw [rangeSumQ_split (b := {lo_k}) (by decide) (by decide) (by decide)]")
    # Combine chunk bounds explicitly via `add_le_add` + final `norm_num [mmScale]`
    tlines.append("  refine le_trans (add_le_add_left mid" + f"{tag}C{chunk_infos[-1][0]}_le _) ?_" if False else "  have h0 := mid" + f"{tag}C{chunk_infos[0][0]}_le")
    for k in range(1, len(chunk_infos)):
        idx, lo, hi, ch_u = chunk_infos[k]
        tlines.append(f"  have h{k} := mid{tag}C{idx}_le")
    tlines.append("  norm_num [mmScale] at *")
    tlines.append("  linarith")
    tlines.append("")
    # Clean ceiling in units of 10^-6
    ub_1e6 = (total_u + 10**6 - 1) // 10**6
    tlines.append(f"theorem midSumQ_{tag}_lt : midSumQ {pchar_lean(p_ch)} {c_num} < ({ub_1e6} : ℚ) / 1000000 := by")
    tlines.append(f"  have h := midSumQ_{tag}_le")
    tlines.append(f"  have hq : ({total_u} : ℚ) / mmScale < ({ub_1e6} : ℚ) / 1000000 := by norm_num [mmScale]")
    tlines.append("  linarith")
    tlines.append("")
    tlines.append("end ChenPosV2")
    (LEAN_DIR / f"{tot_mod}.lean").write_text("\n".join(tlines) + "\n", encoding="utf-8", newline="\n")
    return total_u, chunk_mods + [tot_mod], tot_ret, tot_l66


# ---------------------------------------------------------------------------
# AppStripV2 exact certificate helpers (`log12Hi4` + `checkM0` with margin!)
# ---------------------------------------------------------------------------

def log12_hi4_n(p: int, q: int, den: int = 1_000_000) -> int:
    assert 0 < q <= p <= 2 * q
    a = p - q
    b = p + q
    a2 = a * a
    b2 = b * b
    D = 315 * (b**7) * (4 * p * q)
    N = 8 * p * q * a * (315 * (b2**3) + 105 * a2 * (b2**2) + 63 * (a2**2) * b2 + 45 * (a2**3)) + 70 * (a**9)
    val = (N * den + D - 1) // D
    assert N * den <= val * D
    return val


def make_m0_cert(num: int, den: int) -> tuple[int, int, int, int]:
    assert num > 0 and den > 0
    g = math.gcd(num, den)
    sN, sD = num // g, den // g
    if sN <= sD:
        u = (100_000 * sD + sN - 1) // sN
        assert 100_000 * sD <= u * sN
        return (sN, sD, 0, u)
    s0N, s0D = (sN, sD) if 2 * sN <= 5 * sD else (5, 2)
    if s0N <= 2 * s0D:
        lhiN = log12_hi4_n(s0N, s0D, 1_000_000)
    else:
        lhiN = LN2_HI_N + log12_hi4_n(s0N, 2 * s0D, 1_000_000)
    denom = 2_000_000 * s0N - 1_000_000 * s0D - s0N * lhiN
    assert denom > 0
    u = (100_000_000_000 * s0D + denom - 1) // denom
    assert 100_000_000_000 * s0D <= u * denom
    return (sN, sD, lhiN, u)


def fmt_cert4(t: tuple[int, int, int, int]) -> str:
    return f"({t[0]}, {t[1]}, {t[2]}, {t[3]})"


def fmt_cert3(t: tuple[int, int, int]) -> str:
    return f"({t[0]}, {t[1]}, {t[2]})"


def gen_appstrip_geom(
    gname: str,
    alpha_u: int,
    beta_u: int,
    n_sub: int,
    param_ref: str,
    r_num: int,
    l0_num: int,
) -> tuple[dict, str]:
    """Generate shared `UReal` certificates for one ramp geometry (`B=3738, C=4065, A=4300, rp=70, z=697/30000`)."""
    B_u, C_u, A_u, rp_u = 3738, 4065, 4300, 70
    dCB = C_u - B_u  # 327
    z_n, z_d = 697, 30000  # 0.4997 - 0.4300 = 0.0697, /3

    def xU_i1(j: int) -> int:
        return B_u * n_sub + j * dCB if j <= n_sub else A_u * n_sub

    def tU_i1(k: int) -> int:
        return (k + 1) * beta_u if k < n_sub else beta_u * n_sub + (k - n_sub + 1) * (alpha_u - beta_u)

    def xU_i2(j: int) -> int:
        return B_u if j == 0 else (C_u + rp_u if j == 1 else A_u)

    def tU_i2(k: int) -> int:
        return (k + 1) * 100 if k < n_sub else 100 * n_sub + (k - n_sub + 1) * (beta_u - 100)

    # I0 certs (n_sub + 2 entries)
    i0 = [make_m0_cert(150 * (4998 * n_sub - xU_i1(j)), 697 * alpha_u * n_sub) for j in range(n_sub + 2)]
    # I1 certs (2 * n_sub * (n_sub + 2) entries)
    i1 = []
    for k in range(2 * n_sub):
        tU = tU_i1(k)
        mtU = max(tU, beta_u * n_sub)
        for j in range(n_sub + 2):
            xU = xU_i1(j)
            num = 150 * (4998 * n_sub - xU) - 697 * tU // 2  # wait: avoid integer division!
            # Exact: 4998/10000 - xU/(10000*n_sub) - (tU/(100*n_sub))*(697/30000)
            # Multiply by 3_000_000 * n_sub:
            # 300 * (4998 * n_sub - xU) - 697 * tU
            # Denom: 2 * (697/30000) * (mtU/(100*n_sub)) * 3_000_000 * n_sub = 2 * 697 * mtU
            num_ex = 300 * (4998 * n_sub - xU) - 697 * tU
            den_ex = 2 * 697 * mtU
            i1.append(make_m0_cert(num_ex, den_ex))

    # I2 certs (2 * n_sub * 3 entries)
    i2 = []
    for k in range(2 * n_sub):
        tU = tU_i2(k)
        mtU = max(tU, 100 * n_sub)
        for j in range(3):
            xU = xU_i2(j)
            # Multiply by 1_500_000 * n_sub:
            # 150 * (4998 - xU) * n_sub - 697 * tU
            # Denom: 697 * mtU
            i2.append(make_m0_cert(150 * (4998 - xU) * n_sub - 697 * tU, 697 * mtU))

    # I2 logs (n_sub entries)
    i2_logs = []
    for k in range(n_sub):
        p = 100 * n_sub + (k + 1) * (beta_u - 100)
        q = 100 * n_sub + k * (beta_u - 100)
        i2_logs.append((p, q, log12_hi4_n(p, q, 1_000_000)))

    # I3 cert & log
    i3_cert = make_m0_cert(150 * (4998 - B_u) - 3 * 697 * 50, 697 * 100)
    # Check: (0.4998 - (0.3738 + 3*697/30000)) / (2*697/30000) = (0.4998 - 0.3738 - 0.0697) / (697/15000) = 0.0563 * 15000 / 697 = 1689 / 1394
    assert i3_cert[0] == 1689 and i3_cert[1] == 1394, f"got {i3_cert}"
    # LReal(z/2, rp) = 1 + log(697 / 420)
    i3_log = (697, 420, log12_hi4_n(697, 420, 1_000_000))

    # Split I1 into chunks of <= 80 entries for instant elaboration & kernel decide
    i1_chunks = [i1[s : s + 80] for s in range(0, len(i1), 80)]

    mod_name = f"AppStripV2{gname}"
    lines = [
        "import ChenPosV2.AppStripV2Defs",
        "import Mathlib.Tactic.IntervalCases",
        "",
        f"/-! # Shared `UReal` Kernel Certificates — Geometry `{gname}` (`n_sub = {n_sub}`) (Author: nap) -/",
        "",
        "namespace ChenPosV2",
        "",
        "open ChenPos",
        "",
        f"def g{gname}AlphaU : ℕ := {alpha_u}",
        f"def g{gname}BetaU : ℕ := {beta_u}",
        f"def g{gname}NSub : ℕ := {n_sub}",
        "",
        f"def g{gname}I0Certs : List (ℕ × ℕ × ℕ × ℕ) := [",
        "  " + ", ".join(fmt_cert4(t) for t in i0),
        "]",
    ]
    for ci, ch in enumerate(i1_chunks):
        lines.append(f"private def g{gname}I1C{ci} : List (ℕ × ℕ × ℕ × ℕ) := [")
        for s in range(0, len(ch), 8):
            comma = "," if s + 8 < len(ch) else ""
            lines.append("  " + ", ".join(fmt_cert4(t) for t in ch[s : s + 8]) + comma)
        lines.append("]")
    lines.append(
        f"def g{gname}I1Certs : List (ℕ × ℕ × ℕ × ℕ) := "
        + " ++ ".join(f"g{gname}I1C{ci}" for ci in range(len(i1_chunks)))
    )
    lines += [
        f"def g{gname}I2Certs : List (ℕ × ℕ × ℕ × ℕ) := [",
    ]
    for s in range(0, len(i2), 6):
        comma = "," if s + 6 < len(i2) else ""
        lines.append("  " + ", ".join(fmt_cert4(t) for t in i2[s : s + 6]) + comma)
    lines += [
        "]",
        f"def g{gname}I2Logs : List (ℕ × ℕ × ℕ) := [",
        "  " + ", ".join(fmt_cert3(t) for t in i2_logs),
        "]",
        f"def g{gname}I3Cert : ℕ × ℕ × ℕ × ℕ := {fmt_cert4(i3_cert)}",
        f"def g{gname}I3Log : ℕ × ℕ × ℕ := {fmt_cert3(i3_log)}",
        "",
        f"def checkG{gname}I0Entry (j : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=",
        f"  let xU := if j ≤ {n_sub} then 3738 * {n_sub} + j * 327 else 4300 * {n_sub}",
        f"  let num := 150 * (4998 * {n_sub} - xU)",
        f"  let den := 697 * {alpha_u} * {n_sub}",
        f"  checkM0 t.1 t.2.1 t.2.2.1 t.2.2.2 && decide (0 < t.2.1 ∧ xU < 4998 * {n_sub} ∧ num * t.2.1 = t.1 * den)",
        "",
        f"def checkG{gname}I1Entry (idx : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=",
        f"  let k := idx / {n_sub + 2}; let j := idx % {n_sub + 2}",
        f"  let tU := if k < {n_sub} then (k + 1) * {beta_u} else {beta_u} * {n_sub} + (k - {n_sub} + 1) * {alpha_u - beta_u}",
        f"  let xU := if j ≤ {n_sub} then 3738 * {n_sub} + j * 327 else 4300 * {n_sub}",
        f"  let num := 300 * (4998 * {n_sub} - xU) - 697 * tU",
        f"  let den := 2 * 697 * max tU ({beta_u} * {n_sub})",
        f"  checkM0 t.1 t.2.1 t.2.2.1 t.2.2.2 && decide (0 < t.2.1 ∧ 697 * tU < 300 * (4998 * {n_sub} - xU) ∧ xU < 4998 * {n_sub} ∧ num * t.2.1 = t.1 * den)",
        "",
        f"def checkG{gname}I2Entry (idx : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=",
        f"  let k := idx / 3; let j := idx % 3",
        f"  let tU := if k < {n_sub} then (k + 1) * 100 else 100 * {n_sub} + (k - {n_sub} + 1) * {beta_u - 100}",
        f"  let xU := if j = 0 then 3738 else if j = 1 then 4135 else 4300",
        f"  let num := 150 * (4998 - xU) * {n_sub} - 697 * tU",
        f"  let den := 697 * max tU (100 * {n_sub})",
        f"  checkM0 t.1 t.2.1 t.2.2.1 t.2.2.2 && decide (0 < t.2.1 ∧ 697 * tU < 150 * (4998 - xU) * {n_sub} ∧ num * t.2.1 = t.1 * den)",
        "",
        f"private def chkIdx (f : ℕ → ℕ × ℕ × ℕ × ℕ → Bool) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool",
        "  | _, [] => true",
        "  | idx, t :: ts => f idx t && chkIdx f (idx + 1) ts",
        "",
        "private lemma chkIdx_getElem {f : ℕ → ℕ × ℕ × ℕ × ℕ → Bool} :",
        "    ∀ (start : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)), chkIdx f start l = true →",
        "    ∀ k (hk : k < l.length), f (start + k) (l[k]'hk) = true",
        "  | _, [], _, k, hk => by simp at hk",
        "  | start, t :: ts, h, 0, _ => by",
        "    simp only [chkIdx, Bool.and_eq_true] at h; simpa using h.1",
        "  | start, t :: ts, h, k + 1, hk => by",
        "    simp only [chkIdx, Bool.and_eq_true] at h",
        "    have ih := chkIdx_getElem (start + 1) ts h.2 k (by simp at hk; omega)",
        "    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih",
        "",
        f"private lemma chkIdx_append {{f : ℕ → ℕ × ℕ × ℕ × ℕ → Bool}} :",
        "    ∀ (start : ℕ) (a b : List (ℕ × ℕ × ℕ × ℕ)),",
        "    chkIdx f start a = true → chkIdx f (start + a.length) b = true →",
        "    chkIdx f start (a ++ b) = true",
        "  | start, [], b, _, hb => by simpa using hb",
        "  | start, t :: ts, b, ha, hb => by",
        "    simp only [List.cons_append, chkIdx, Bool.and_eq_true] at ha ⊢",
        "    exact ⟨ha.1, chkIdx_append (start + 1) ts b ha.2 (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩",
        "",
        f"theorem g{gname}I0_len : g{gname}I0Certs.length = {n_sub + 2} := by decide",
        f"theorem g{gname}I1_len : g{gname}I1Certs.length = {2 * n_sub * (n_sub + 2)} := by",
        f"  simp only [g{gname}I1Certs, List.length_append, "
        + ", ".join(f"show g{gname}I1C{ci}.length = {len(ch)} by decide" for ci, ch in enumerate(i1_chunks))
        + "]",
        f"theorem g{gname}I2_len : g{gname}I2Certs.length = {2 * n_sub * 3} := by decide",
        f"theorem g{gname}I2Logs_len : g{gname}I2Logs.length = {n_sub} := by decide",
        "",
        f"theorem g{gname}I0_ok : chkIdx checkG{gname}I0Entry 0 g{gname}I0Certs = true := by decide",
    ]
    off = 0
    for ci, ch in enumerate(i1_chunks):
        lines.append(
            f"private theorem g{gname}I1C{ci}_ok : chkIdx checkG{gname}I1Entry {off} g{gname}I1C{ci} = true := by decide"
        )
        off += len(ch)
    # Assemble right-nested chkIdx_append chain
    lines.append(f"theorem g{gname}I1_ok : chkIdx checkG{gname}I1Entry 0 g{gname}I1Certs = true := by")
    lines.append(f"  unfold g{gname}I1Certs")
    for ci, ch in enumerate(i1_chunks):
        lines.append(f"  have hl{ci} : g{gname}I1C{ci}.length = {len(ch)} := by decide")
    lines.append("  simp only [List.append_assoc]")
    run_off = 0
    for ci in range(len(i1_chunks) - 1):
        nxt_off = run_off + len(i1_chunks[ci])
        lines.append(f"  refine chkIdx_append {run_off} g{gname}I1C{ci} _ g{gname}I1C{ci}_ok ?_")
        lines.append(f"  rw [hl{ci}, show {run_off} + {len(i1_chunks[ci])} = {nxt_off} by decide]")
        run_off = nxt_off
    lines.append(f"  exact g{gname}I1C{len(i1_chunks) - 1}_ok")
    lines += [
        f"theorem g{gname}I2_ok : chkIdx checkG{gname}I2Entry 0 g{gname}I2Certs = true := by decide",
        f"theorem g{gname}I2Logs_ok : g{gname}I2Logs.all (fun t => checkLog12Hi4 t.1 t.2.1 t.2.2 1000000) = true := by decide",
        f"theorem g{gname}I3Cert_ok : checkM0 g{gname}I3Cert.1 g{gname}I3Cert.2.1 g{gname}I3Cert.2.2.1 g{gname}I3Cert.2.2.2 = true := by decide",
        f"theorem g{gname}I3Log_ok : checkLog12Hi4 g{gname}I3Log.1 g{gname}I3Log.2.1 g{gname}I3Log.2.2 1000000 = true := by decide",
        "",
        f"def g{gname}I0U : List ℕ := g{gname}I0Certs.map (fun t => t.2.2.2)",
        f"def g{gname}I1U (k : ℕ) : List ℕ := ((g{gname}I1Certs.drop (k * {n_sub + 2})).take {n_sub + 2}).map (fun t => t.2.2.2)",
        "",
        f"theorem g{gname}_U0_le (p : RampParams) (hB : p.B = 3738 / 10000) (hC : p.C = 4065 / 10000)",
        f"    (hA : p.A = 43 / 100) (hal : p.alpha = {alpha_u} / 100)",
        f"    (j : ℕ) (hj : j < {n_sub + 2}) :",
        f"    UReal p (if j ≤ {n_sub} then (tPt p {n_sub} j : ℝ) else (p.A : ℝ)) (p.alpha : ℝ) ≤",
        f"    ((g{gname}I0U.getD j 0 : ℚ) : ℝ) / 100000 := by",
        f"  have hj' : j < g{gname}I0Certs.length := by rw [g{gname}I0_len]; exact hj",
        f"  have hok := chkIdx_getElem 0 g{gname}I0Certs g{gname}I0_ok j hj'",
        f"  simp only [Nat.zero_add, checkG{gname}I0Entry, Bool.and_eq_true] at hok",
        f"  have ⟨hc, hnat⟩ := hok",
        f"  have ⟨hDpos, hxlt, heq_n⟩ := of_decide_eq_true hnat",
        f"  set t := g{gname}I0Certs[j]'hj'",
        f"  have hget : g{gname}I0U.getD j 0 = t.2.2.2 := by",
        f"    simp [g{gname}I0U, List.getD, List.getElem?_map, List.getElem?_eq_getElem hj', t]",
        f"  rw [hget]",
        f"  unfold UReal",
        f"  have hz : p.z = 697 / 30000 := by unfold RampParams.z; rw [hA]; norm_num",
        f"  have hD_ne : (t.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'",
        f"  have harg : (4998 / 10000 - (if j ≤ {n_sub} then (tPt p {n_sub} j : ℝ) else (p.A : ℝ))) /",
        f"      (2 * (p.z : ℝ) * (p.alpha : ℝ)) = (t.1 : ℝ) / (t.2.1 : ℝ) := by",
        f"    have hmul : ((150 * (4998 * {n_sub} - (if j ≤ {n_sub} then 3738 * {n_sub} + j * 327 else 4300 * {n_sub})) : ℕ) : ℝ) * (t.2.1 : ℝ) =",
        f"        (t.1 : ℝ) * ((697 * {alpha_u} * {n_sub} : ℕ) : ℝ) := by exact_mod_cast heq_n",
        f"    have hsub_r : ((4998 * {n_sub} - (if j ≤ {n_sub} then 3738 * {n_sub} + j * 327 else 4300 * {n_sub}) : ℕ) : ℝ) =",
        f"        4998 * {n_sub} - ((if j ≤ {n_sub} then 3738 * {n_sub} + j * 327 else 4300 * {n_sub} : ℕ) : ℝ) := by",
        f"      rw [Nat.cast_sub hxlt.le]; push_cast; ring",
        f"    rw [Nat.cast_mul, hsub_r] at hmul",
        f"    have hden_ne : (2 : ℝ) * (p.z : ℝ) * (p.alpha : ℝ) ≠ 0 := by rw [hz, hal]; norm_num",
        f"    rw [div_eq_div_iff hden_ne hD_ne]",
        f"    unfold tPt; rw [hB, hC, hA, hz, hal]; split_ifs at hmul ⊢ <;> (push_cast at hmul ⊢; linarith)",
        f"  rw [harg]; exact M0_le_of_check hc",
        "",
        f"theorem g{gname}_U1_le (p : RampParams) (hB : p.B = 3738 / 10000) (hC : p.C = 4065 / 10000)",
        f"    (hA : p.A = 43 / 100) (hal : p.alpha = {alpha_u} / 100) (hbe : p.beta = {beta_u} / 100)",
        f"    (k j : ℕ) (hk : k < {2 * n_sub}) (hj : j < {n_sub + 2}) :",
        f"    let tQ : ℚ := if k < {n_sub} then ((k : ℚ) + 1) * p.beta / {n_sub}",
        f"                  else p.beta + ((k - {n_sub} : ℕ) + 1 : ℚ) * (p.alpha - p.beta) / {n_sub}",
        f"    UReal p ((if j ≤ {n_sub} then (tPt p {n_sub} j : ℝ) else (p.A : ℝ)) + (tQ : ℝ) * (p.z : ℝ))",
        f"      (max (tQ : ℝ) (p.beta : ℝ)) ≤ (((g{gname}I1U k).getD j 0 : ℚ) : ℝ) / 100000 := by",
        f"  intro tQ",
        f"  have hidx_lt : k * {n_sub + 2} + j < g{gname}I1Certs.length := by rw [g{gname}I1_len]; nlinarith",
        f"  have hok := chkIdx_getElem 0 g{gname}I1Certs g{gname}I1_ok (k * {n_sub + 2} + j) hidx_lt",
        f"  simp only [Nat.zero_add, checkG{gname}I1Entry, Bool.and_eq_true] at hok",
        f"  rw [show (k * {n_sub + 2} + j) / {n_sub + 2} = k by omega,",
        f"      show (k * {n_sub + 2} + j) % {n_sub + 2} = j by omega] at hok",
        f"  have ⟨hc, hnat⟩ := hok",
        f"  have ⟨hDpos, htlt, hxlt, heq_n⟩ := of_decide_eq_true hnat",
        f"  set t := g{gname}I1Certs[k * {n_sub + 2} + j]'hidx_lt",
        f"  have hget : (g{gname}I1U k).getD j 0 = t.2.2.2 := by",
        f"    simp [g{gname}I1U, List.getD, List.getElem?_map, List.getElem?_take_of_lt hj,",
        f"      List.getElem?_drop, List.getElem?_eq_getElem hidx_lt, t]",
        f"  rw [hget]; unfold UReal",
        f"  set tU : ℕ := if k < {n_sub} then (k + 1) * {beta_u} else {beta_u} * {n_sub} + (k - {n_sub} + 1) * {alpha_u - beta_u}",
        f"  set xU : ℕ := if j ≤ {n_sub} then 3738 * {n_sub} + j * 327 else 4300 * {n_sub}",
        f"  have htQ_eq : (tQ : ℝ) = (tU : ℝ) / (100 * {n_sub}) := by",
        f"    dsimp [tQ, tU]; rw [hal, hbe]; split_ifs <;> (push_cast; ring)",
        f"  have hmax : max (tQ : ℝ) (p.beta : ℝ) = ((max tU ({beta_u} * {n_sub}) : ℕ) : ℝ) / (100 * {n_sub}) := by",
        f"    rw [htQ_eq, hbe, show (({beta_u} / 100 : ℚ) : ℝ) = (({beta_u} * {n_sub} : ℕ) : ℝ) / (100 * {n_sub}) by push_cast; ring]",
        f"    by_cases h : tU ≤ {beta_u} * {n_sub}",
        f"    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]",
        f"    · rw [max_eq_left (Nat.le_of_not_ge h), max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_not_ge h) (by norm_num))]",
        f"  have hz : p.z = 697 / 30000 := by unfold RampParams.z; rw [hA]; norm_num",
        f"  have hD_ne : (t.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'",
        f"  have hmax_pos : (0 : ℝ) < ((max tU ({beta_u} * {n_sub}) : ℕ) : ℝ) := by",
        f"    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < {beta_u} * {n_sub}) (le_max_right _ _))",
        f"  have harg : (4998 / 10000 - ((if j ≤ {n_sub} then (tPt p {n_sub} j : ℝ) else (p.A : ℝ)) + (tQ : ℝ) * (p.z : ℝ))) /",
        f"      (2 * (p.z : ℝ) * max (tQ : ℝ) (p.beta : ℝ)) = (t.1 : ℝ) / (t.2.1 : ℝ) := by",
        f"    have hmul : ((300 * (4998 * {n_sub} - xU) - 697 * tU : ℕ) : ℝ) * (t.2.1 : ℝ) =",
        f"        (t.1 : ℝ) * ((2 * 697 * max tU ({beta_u} * {n_sub}) : ℕ) : ℝ) := by exact_mod_cast heq_n",
        f"    rw [Nat.cast_sub htlt.le, Nat.cast_mul, Nat.cast_sub hxlt.le] at hmul",
        f"    push_cast at hmul",
        f"    have hden_ne : (2 : ℝ) * (697 / 30000) * (((max tU ({beta_u} * {n_sub}) : ℕ) : ℝ) / (100 * {n_sub})) ≠ 0 := by positivity",
        f"    rw [hmax, htQ_eq, hz]; push_cast at hden_ne ⊢",
        f"    rw [div_eq_div_iff hden_ne hD_ne]",
        f"    have hx_eq : (if j ≤ {n_sub} then (tPt p {n_sub} j : ℝ) else (p.A : ℝ)) = (xU : ℝ) / (10000 * {n_sub}) := by",
        f"      dsimp [xU]; unfold tPt; rw [hB, hC, hA]; split_ifs <;> (push_cast; ring)",
        f"    rw [hx_eq]; linarith",
        f"  rw [harg]; exact M0_le_of_check hc",
        "",
        f"theorem g{gname}_U2_le (p : RampParams) (hB : p.B = 3738 / 10000) (hC : p.C = 4065 / 10000)",
        f"    (hA : p.A = 43 / 100) (hrp : p.rp = 7 / 1000) (hbe : p.beta = {beta_u} / 100)",
        f"    (k j : ℕ) (hk : k < {2 * n_sub}) (hj : j < 3) :",
        f"    let tQ : ℚ := if k < {n_sub} then ((k : ℚ) + 1) / {n_sub}",
        f"                  else 1 + ((k - {n_sub} : ℕ) + 1 : ℚ) * (p.beta - 1) / {n_sub}",
        f"    let xQ : ℚ := if j = 0 then p.B else if j = 1 then p.C + p.rp else p.A",
        f"    UReal p ((xQ : ℝ) + 2 * (tQ : ℝ) * (p.z : ℝ)) (max (tQ : ℝ) 1) ≤",
        f"      ((g{gname}I2Certs.getD (3 * k + j) (0, 0, 0, 0)).2.2.2 : ℝ) / 100000 := by",
        f"  intro tQ xQ",
        f"  have hidx_lt : 3 * k + j < g{gname}I2Certs.length := by rw [g{gname}I2_len]; omega",
        f"  have hok := chkIdx_getElem 0 g{gname}I2Certs g{gname}I2_ok (3 * k + j) hidx_lt",
        f"  simp only [Nat.zero_add, checkG{gname}I2Entry, Bool.and_eq_true] at hok",
        f"  rw [show (3 * k + j) / 3 = k by omega, show (3 * k + j) % 3 = j by omega] at hok",
        f"  have ⟨hc, hnat⟩ := hok",
        f"  have ⟨hDpos, htlt, heq_n⟩ := of_decide_eq_true hnat",
        f"  set t := g{gname}I2Certs[3 * k + j]'hidx_lt",
        f"  have hget : g{gname}I2Certs.getD (3 * k + j) (0, 0, 0, 0) = t := by",
        f"    simp [List.getD, List.getElem?_eq_getElem hidx_lt, t]",
        f"  rw [hget]; unfold UReal",
        f"  set tU : ℕ := if k < {n_sub} then (k + 1) * 100 else 100 * {n_sub} + (k - {n_sub} + 1) * {beta_u - 100}",
        f"  set xU : ℕ := if j = 0 then 3738 else if j = 1 then 4135 else 4300",
        f"  have htQ_eq : (tQ : ℝ) = (tU : ℝ) / (100 * {n_sub}) := by",
        f"    dsimp [tQ, tU]; rw [hbe]; split_ifs <;> (push_cast; ring)",
        f"  have hxQ_eq : (xQ : ℝ) = (xU : ℝ) / 10000 := by",
        f"    dsimp [xQ, xU]; rw [hB, hC, hrp, hA]; split_ifs <;> norm_num",
        f"  have hx_le : xU ≤ 4998 := by dsimp [xU]; split_ifs <;> decide",
        f"  have hmax : max (tQ : ℝ) 1 = ((max tU (100 * {n_sub}) : ℕ) : ℝ) / (100 * {n_sub}) := by",
        f"    rw [htQ_eq, show (1 : ℝ) = ((100 * {n_sub} : ℕ) : ℝ) / (100 * {n_sub}) by push_cast; ring]",
        f"    by_cases h : tU ≤ 100 * {n_sub}",
        f"    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]",
        f"    · rw [max_eq_left (Nat.le_of_not_ge h), max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_not_ge h) (by norm_num))]",
        f"  have hz : p.z = 697 / 30000 := by unfold RampParams.z; rw [hA]; norm_num",
        f"  have hD_ne : (t.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'",
        f"  have hmax_pos : (0 : ℝ) < ((max tU (100 * {n_sub}) : ℕ) : ℝ) := by",
        f"    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 100 * {n_sub}) (le_max_right _ _))",
        f"  have harg : (4998 / 10000 - ((xQ : ℝ) + 2 * (tQ : ℝ) * (p.z : ℝ))) /",
        f"      (2 * (p.z : ℝ) * max (tQ : ℝ) 1) = (t.1 : ℝ) / (t.2.1 : ℝ) := by",
        f"    have hmul : ((150 * (4998 - xU) * {n_sub} - 697 * tU : ℕ) : ℝ) * (t.2.1 : ℝ) =",
        f"        (t.1 : ℝ) * ((697 * max tU (100 * {n_sub}) : ℕ) : ℝ) := by exact_mod_cast heq_n",
        f"    rw [Nat.cast_sub htlt.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx_le] at hmul",
        f"    push_cast at hmul",
        f"    have hden_ne : (2 : ℝ) * (697 / 30000) * (((max tU (100 * {n_sub}) : ℕ) : ℝ) / (100 * {n_sub})) ≠ 0 := by positivity",
        f"    rw [hmax, htQ_eq, hxQ_eq, hz]; push_cast at hden_ne ⊢",
        f"    rw [div_eq_div_iff hden_ne hD_ne]; linarith",
        f"  rw [harg]; exact M0_le_of_check hc",
        "",
        f"theorem g{gname}_log_le (k : ℕ) (hk : k < {n_sub}) :",
        f"    Real.log ((1 + ((k : ℝ) + 1) * (({beta_u} : ℝ) / 100 - 1) / {n_sub}) /",
        f"              (1 + (k : ℝ) * (({beta_u} : ℝ) / 100 - 1) / {n_sub})) ≤",
        f"    ((g{gname}I2Logs.getD k (0, 0, 0)).2.2 : ℝ) / 1000000 := by",
        f"  have hidx : k < g{gname}I2Logs.length := by rw [g{gname}I2Logs_len]; exact hk",
        f"  have hok := log12Hi4_le_of_check ((List.all_eq_true.mp g{gname}I2Logs_ok) _ (List.getElem_mem hidx))",
        f"  have hget : g{gname}I2Logs.getD k (0, 0, 0) = g{gname}I2Logs[k]'hidx := by",
        f"    simp [List.getD, List.getElem?_eq_getElem hidx]",
        f"  rw [hget]",
        f"  have heq : (1 + ((k : ℝ) + 1) * (({beta_u} : ℝ) / 100 - 1) / {n_sub}) /",
        f"      (1 + (k : ℝ) * (({beta_u} : ℝ) / 100 - 1) / {n_sub}) =",
        f"      ((g{gname}I2Logs[k]'hidx).1 : ℝ) / ((g{gname}I2Logs[k]'hidx).2.1 : ℝ) := by",
        f"    interval_cases k <;> norm_num [g{gname}I2Logs]",
        f"  rw [heq]; exact hok",
        "",
        "end ChenPosV2",
    ]
    (LEAN_DIR / f"{mod_name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return {
        "i0": i0, "i1": i1, "i2": i2, "i2_logs": i2_logs,
        "i3_cert": i3_cert, "i3_log": i3_log,
        "n_sub": n_sub, "alpha_u": alpha_u, "beta_u": beta_u,
    }, mod_name


def compute_strip_q_upper(g: dict, c: Fraction, r: Fraction, l0: Fraction) -> dict:
    """Mirror exact Lean `stripBoundQ` rational computation to choose tight clean theorem bounds."""
    n_sub = g["n_sub"]
    B = Fraction(3738, 10000)
    C = Fraction(4065, 10000)
    A = Fraction(43, 100)
    rp = Fraction(7, 1000)
    d = Fraction(1398, 10000)
    h0 = Fraction(496, 1000)
    alpha = Fraction(g["alpha_u"], 100)
    beta = Fraction(g["beta_u"], 100)
    z = (Fraction(4997, 10000) - A) / 3
    b2, b3, b4 = B - r / 2, C + rp / 2, A - rp / 2
    m1 = c - b2
    gamma = m1 / l0
    eta = (c - b3) / (b4 - b3)
    Dramp = eta * (1 - eta) * (A - C - rp) ** 2
    assert eta >= 1 and Dramp <= 0
    H1 = (m1 * (m1 + l0) + Dramp + (rp**2 - r**2) / 12) / 2
    H2 = lambda x: ((c - x) ** 2 + rp**2 / 12) / 2
    pts = [B + k * (C - B) / n_sub for k in range(n_sub + 1)]

    def TB(us: list[int], J: Fraction, Hf) -> Fraction:
        acc = (J - Hf(pts[0])) * Fraction(us[0], 100_000)
        for k in range(n_sub):
            acc += (Hf(pts[k]) - Hf(pts[k + 1])) * Fraction(us[k + 1], 100_000)
        acc += Hf(C) * Fraction(us[n_sub + 1], 100_000)
        return acc

    i0_us = [t[3] for t in g["i0"]]
    I0Q = Fraction(568, 1000) / ((alpha * z) ** 2) * TB(i0_us, H1, H2)

    s1a = Fraction(0)
    s1b = Fraction(0)
    for k in range(n_sub):
        us_a = [t[3] for t in g["i1"][k * (n_sub + 2) : (k + 1) * (n_sub + 2)]]
        s1a += (beta / n_sub) / (beta**2) * TB(us_a, 2 * m1, lambda x: c - x)
        us_b = [t[3] for t in g["i1"][(k + n_sub) * (n_sub + 2) : (k + n_sub + 1) * (n_sub + 2)]]
        lo = beta + k * (alpha - beta) / n_sub
        hi = beta + (k + 1) * (alpha - beta) / n_sub
        s1b += (Fraction(1) / lo - Fraction(1) / hi) * TB(us_b, 2 * m1, lambda x: c - x)
    I1Q = Fraction(568, 1000) / z * (s1a + s1b)

    s2a = Fraction(0)
    s2b = Fraction(0)
    for k in range(n_sub):
        j2_a = (
            (2 * gamma + 1) * Fraction(g["i2"][3 * k][3], 100_000)
            + abs(1 - eta) * Fraction(g["i2"][3 * k + 1][3], 100_000)
            + eta * Fraction(g["i2"][3 * k + 2][3], 100_000)
        )
        s2a += (Fraction(k + 1, n_sub) ** 2 - Fraction(k, n_sub) ** 2) / 2 * j2_a
        j2_b = (
            (2 * gamma + 1) * Fraction(g["i2"][3 * (k + n_sub)][3], 100_000)
            + abs(1 - eta) * Fraction(g["i2"][3 * (k + n_sub) + 1][3], 100_000)
            + eta * Fraction(g["i2"][3 * (k + n_sub) + 2][3], 100_000)
        )
        s2b += Fraction(g["i2_logs"][k][2], 1_000_000) * j2_b
    I2Q = Fraction(568, 1000) * (s2a + s2b)

    u3 = Fraction(g["i3_cert"][3], 100_000)
    lg3 = Fraction(g["i3_log"][2], 1_000_000)
    I3Q = Fraction(568, 1000) * (
        (2 * gamma + 1) * min(Fraction(151, 100), u3) * (z / r)
        + (abs(1 - eta) + eta) * (Fraction(73, 100) * (1 + lg3) + Fraction(151, 100) * Fraction(LN2_HI_N, 1_000_000))
    )
    Isum = I0Q + I1Q + I2Q + I3Q
    Jh = ((Fraction(1, 2) - c) ** 2 - (h0 - c) ** 2) / 2
    strip = Isum * (Fraction(568, 1000) ** 2) / (d**2) * Jh
    return {"I0": I0Q, "I1": I1Q, "I2": I2Q, "I3": I3Q, "Isum": Isum, "strip": strip}


def gen_appstrip_bound_file(tag: str, p_name: str, gname: str, g: dict, c: Fraction, r: Fraction, l0: Fraction) -> tuple[Fraction, str]:
    res = compute_strip_q_upper(g, c, r, l0)
    n_sub = g["n_sub"]
    c_num = int(c * 1000)
    r_u = int(r * 10000)
    alpha_u = g["alpha_u"]
    beta_u = g["beta_u"]
    B = Fraction(3738, 10000)
    C = Fraction(4065, 10000)
    A = Fraction(43, 100)
    rp = Fraction(7, 1000)
    d = Fraction(1398, 10000)
    h0 = Fraction(496, 1000)
    b2, b3, b4 = B - r / 2, C + rp / 2, A - rp / 2
    m1 = c - b2
    gamma = m1 / l0
    eta = (c - b3) / (b4 - b3)
    Dramp = eta * (1 - eta) * (A - C - rp) ** 2
    H1 = (m1 * (m1 + l0) + Dramp + (rp**2 - r**2) / 12) / 2
    H2 = lambda x: ((c - x) ** 2 + rp**2 / 12) / 2
    h0_diff_q = H1 - H2(B)
    hc_q = H2(C)
    c0_q = 2 * gamma + 1
    c1_q = abs(1 - eta)
    c2_q = eta
    D_ge = math.lcm(c0_q.denominator, c1_q.denominator, c2_q.denominator)
    C0_n = int(c0_q * D_ge)
    C1_n = int(c1_q * D_ge)
    C2_n = int(c2_q * D_ge)
    assert C0_n >= 0 and C1_n >= 0 and C2_n >= 0
    # Per-interval tight 10^-10 ceiling for I1 s1b
    z_q = (Fraction(4997, 10000) - A) / 3
    i0_ub_n = math.ceil(res["I0"] * 10**6)
    i1_ub_n = math.ceil(res["I1"] * 10**6)
    i2_ub_n = math.ceil(res["I2"] * 10**6)
    i3_ub_n = math.ceil(res["I3"] * 10**6)
    isum_ub_n = math.ceil((Fraction(i0_ub_n + i1_ub_n + i2_ub_n + i3_ub_n, 10**6)) * 1000)
    # Exact pure-Nat ceilings for I0 middle sum, I1 s1a sum, I1 s1b per-k, I2 s2a/s2b sums
    i0_mid_nat = sum(
        ((2 * c_num * 10 - 7476) * n_sub - (2 * k + 1) * 327) * 327 * g["i0"][k + 1][3]
        for k in range(n_sub)
    )
    def j1_num_py(us: list[int]) -> int:
        return (
            n_sub * (c_num * 10 - 3738 + r_u) * us[0]
            + 327 * sum(us[k + 1] for k in range(n_sub))
            + n_sub * (c_num * 10 - 4065) * us[n_sub + 1]
        )
    s1a_nat = sum(j1_num_py([t[3] for t in g["i1"][k * (n_sub + 2) : (k + 1) * (n_sub + 2)]]) for k in range(n_sub))
    s1b_ubs: list[int] = []
    for k in range(n_sub):
        us_b = [t[3] for t in g["i1"][(k + n_sub) * (n_sub + 2) : (k + n_sub + 1) * (n_sub + 2)]]
        jn = j1_num_py(us_b)
        lo_u = beta_u * n_sub + k * (alpha_u - beta_u)
        hi_u = lo_u + (alpha_u - beta_u)
        # ((alpha_u - beta_u) * 100 * n_sub * jn) / (lo_u * hi_u * 10000 * n_sub * 100000) <= ub / 10^10
        num = (alpha_u - beta_u) * 100 * n_sub * jn * 10**10
        den = lo_u * hi_u * 10000 * n_sub * 100000
        s1b_ubs.append((num + den - 1) // den)
    s1b_sum_ub = sum(s1b_ubs)
    # Check I1 ceiling fits i1_ub_n
    s1a_q = Fraction(100, beta_u * n_sub * 10000 * n_sub * 100000) * s1a_nat
    i1_tight_q = Fraction(568, 1000) / z_q * (s1a_q + Fraction(s1b_sum_ub, 10**10))
    if i1_tight_q > Fraction(i1_ub_n, 10**6):
        i1_ub_n = math.ceil(i1_tight_q * 10**6)
    isum_ub_n = math.ceil(Fraction(i0_ub_n + i1_ub_n + i2_ub_n + i3_ub_n, 10**6) * 1000)
    def j2_nat_py(k: int) -> int:
        return C0_n * g["i2"][3 * k][3] + C1_n * g["i2"][3 * k + 1][3] + C2_n * g["i2"][3 * k + 2][3]
    s2a_nat = sum((2 * k + 1) * j2_nat_py(k) for k in range(n_sub))
    s2b_nat = sum(g["i2_logs"][k][2] * j2_nat_py(k + n_sub) for k in range(n_sub))
    # Clean strict ceiling in units of 10^-6 for strip
    Jh = ((Fraction(1, 2) - c) ** 2 - (h0 - c) ** 2) / 2
    strip_from_isum = Fraction(isum_ub_n, 1000) * (Fraction(568, 1000) ** 2) / (d**2) * Jh
    strip_ub_n = math.floor(strip_from_isum * 1_000_000) + 1
    assert strip_from_isum < Fraction(strip_ub_n, 1_000_000)
    coef_strip_q = (Fraction(568, 1000) ** 2) / (d**2) * Jh
    mod_name = f"AppStripV2{tag}"
    s1b_ubs_lean = "[" + ", ".join(str(x) for x in s1b_ubs) + "]"
    lines = [
        f"import ChenPosV2.AppStripV2{gname}",
        "",
        f"/-! # Appendix A V2 Certified Strip Bound `{tag}` (`n_sub = {n_sub}`) (Author: nap) -/",
        "",
        "namespace ChenPosV2",
        "",
        "open ChenPos Finset",
        "open scoped BigOperators",
        "",
        f"private lemma strip_{tag}_I0_le : I0Real {p_name} {n_sub} ≤",
        f"    (((568 / 1000 : ℚ) / ({p_name}.alpha * {p_name}.z) ^ 2 *",
        f"      TBoundQ {p_name} {n_sub} g{gname}I0U {p_name}.H1 {p_name}.H2 : ℚ) : ℝ) := by",
        f"  unfold I0Real",
        f"  have hH_eq : ∀ q : ℚ, ({p_name}.H2 q : ℝ) = H2Real {p_name} (q : ℝ) := by",
        f"    intro q; unfold RampParams.H2 H2Real",
        f"    have hd : max (0 : ℚ) {p_name}.Dramp = 0 := by",
        f"      norm_num [RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"    rw [hd]; push_cast; ring",
        f"  have hH0 : {p_name}.H2 (tPt {p_name} {n_sub} 0) ≤ {p_name}.H1 := by",
        f"    norm_num [RampParams.H2, RampParams.H1, RampParams.Dramp, RampParams.eta, RampParams.m1,",
        f"      RampParams.b2, RampParams.b3, RampParams.b4, tPt, {p_name}, p3Params]",
        f"  have hH_dec : ∀ k < {n_sub}, {p_name}.H2 (tPt {p_name} {n_sub} (k + 1)) ≤ {p_name}.H2 (tPt {p_name} {n_sub} k) := by",
        f"    intro k hk; unfold RampParams.H2 tPt",
        f"    have hd : max (0 : ℚ) {p_name}.Dramp = 0 := by",
        f"      norm_num [RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"    rw [hd]",
        f"    have hB : {p_name}.B = 3738 / 10000 := by norm_num [{p_name}, p3Params]",
        f"    have hC : {p_name}.C = 4065 / 10000 := by norm_num [{p_name}, p3Params]",
        f"    have hcle : {p_name}.C ≤ {p_name}.c := by norm_num [{p_name}, p3Params]",
        f"    have hkq : (k : ℚ) + 1 ≤ {n_sub} := by exact_mod_cast hk",
        f"    have h0q : (0 : ℚ) ≤ k := Nat.cast_nonneg k",
        f"    rw [hB, hC] at *; push_cast; nlinarith",
        f"  have hHC : 0 ≤ {p_name}.H2 {p_name}.C := by",
        f"    norm_num [RampParams.H2, RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"  have hU_pt : ∀ k ≤ {n_sub}, UReal {p_name} (tPt {p_name} {n_sub} k : ℝ) ({p_name}.alpha : ℝ) ≤",
        f"      ((g{gname}I0U.getD k 0 : ℚ) : ℝ) / 100000 := fun k hk => by",
        f"    simpa [Nat.le_of_lt_succ (by omega : k < {n_sub + 1})] using",
        f"      g{gname}_U0_le {p_name} (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params])",
        f"        (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params]) k (by omega)",
        f"  have hU_A : UReal {p_name} ({p_name}.A : ℝ) ({p_name}.alpha : ℝ) ≤",
        f"      ((g{gname}I0U.getD ({n_sub} + 1) 0 : ℚ) : ℝ) / 100000 := by",
        f"    simpa [show ¬({n_sub} + 1 ≤ {n_sub}) by omega] using",
        f"      g{gname}_U0_le {p_name} (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params])",
        f"        (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params]) ({n_sub} + 1) (by omega)",
        f"  have htC : tPt {p_name} {n_sub} {n_sub} = {p_name}.C := by",
        f"    norm_num [tPt, {p_name}, p3Params]",
        f"  have hT := TReal_le_TBoundQ {p_name} {n_sub} (fun x => UReal {p_name} x ({p_name}.alpha : ℝ))",
        f"    {p_name}.H1 {p_name}.H2 (H2Real {p_name}) g{gname}I0U hH_eq hH0 hH_dec hHC hU_pt hU_A htC",
        f"  have hcoef : (0 : ℝ) ≤ (568 / 1000 : ℝ) / (({p_name}.alpha : ℝ) * ({p_name}.z : ℝ)) ^ 2 := by",
        f"    norm_num [RampParams.z, {p_name}, p3Params]",
        f"  have hm := mul_le_mul_of_nonneg_left hT hcoef",
        f"  push_cast at hm ⊢; exact hm",
        "",
        f"private lemma strip_{tag}_I1_le : I1Real {p_name} {n_sub} ≤",
        f"    (((568 / 1000 : ℚ) / {p_name}.z *",
        f"      (((List.range {n_sub}).map fun (k : ℕ) => ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum +",
        f"       ((List.range {n_sub}).map fun (k : ℕ) =>",
        f"          (1 / ({p_name}.beta + (k : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"           1 / ({p_name}.beta + ((k : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U (k + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum) : ℚ) : ℝ) := by",
        f"  have hJ1 : ∀ (k : ℕ), k < {2 * n_sub} →",
        f"      let tQ : ℚ := if k < {n_sub} then ((k : ℚ) + 1) * {p_name}.beta / {n_sub}",
        f"                    else {p_name}.beta + ((k - {n_sub} : ℕ) + 1 : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}",
        f"      J1Real {p_name} {n_sub} (tQ : ℝ) ≤",
        f"        (TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x) : ℝ) := by",
        f"    intro k hk tQ",
        f"    have hU := fun j (hj : j < {n_sub + 2}) =>",
        f"      g{gname}_U1_le {p_name} (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params])",
        f"        (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params])",
        f"        (by norm_num [{p_name}, p3Params]) k j hk hj",
        f"    unfold J1Real",
        f"    refine TReal_le_TBoundQ {p_name} {n_sub} _ (2 * {p_name}.m1) (fun x => {p_name}.c - x)",
        f"      (fun x => ({p_name}.c : ℝ) - x) (g{gname}I1U k) (fun q => by push_cast; ring)",
        f"      (by norm_num [tPt, RampParams.m1, RampParams.b2, {p_name}, p3Params])",
        f"      (fun j hj => by",
        f"        unfold tPt; have hBC : {p_name}.B < {p_name}.C := by norm_num [{p_name}, p3Params]",
        f"        push_cast; nlinarith [div_pos (sub_pos.mpr hBC) (by norm_num : (0 : ℚ) < {n_sub})])",
        f"      (by norm_num [{p_name}, p3Params])",
        f"      (fun j hj => by simpa [tQ, hj] using hU j (by omega))",
        f"      (by simpa [tQ, show ¬({n_sub} + 1 ≤ {n_sub}) by omega] using hU ({n_sub} + 1) (by omega))",
        f"      (by norm_num [tPt, {p_name}, p3Params])",
        f"  unfold I1Real",
        f"  have hA : (∑ k ∈ Finset.range {n_sub},",
        f"        (({p_name}.beta : ℝ) / {n_sub}) / ({p_name}.beta : ℝ) ^ 2 *",
        f"        J1Real {p_name} {n_sub} ((k + 1 : ℝ) * ({p_name}.beta : ℝ) / {n_sub})) ≤",
        f"      ((((List.range {n_sub}).map fun (k : ℕ) => ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum : ℚ) : ℝ) := by",
        f"    have hL : ∀ m ≤ {n_sub},",
        f"        (∑ k ∈ Finset.range m, (({p_name}.beta : ℝ) / {n_sub}) / ({p_name}.beta : ℝ) ^ 2 *",
        f"          J1Real {p_name} {n_sub} ((k + 1 : ℝ) * ({p_name}.beta : ℝ) / {n_sub})) ≤",
        f"        ((((List.range m).map fun (k : ℕ) => ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum : ℚ) : ℝ) := by",
        f"      intro m; induction m with",
        f"      | zero => intro _; simp",
        f"      | succ m ih =>",
        f"        intro hm",
        f"        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]",
        f"        have h1 := hJ1 m (by omega); simp only [show m < {n_sub} by omega, ite_true] at h1",
        f"        have hc : (0 : ℝ) ≤ (({p_name}.beta : ℝ) / {n_sub}) / ({p_name}.beta : ℝ) ^ 2 := by norm_num [{p_name}, p3Params]",
        f"        have hstep : (({p_name}.beta : ℝ) / {n_sub}) / ({p_name}.beta : ℝ) ^ 2 *",
        f"            J1Real {p_name} {n_sub} ((m + 1 : ℝ) * ({p_name}.beta : ℝ) / {n_sub}) ≤",
        f"            ((({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"              TBoundQ {p_name} {n_sub} (g{gname}I1U m) (2 * {p_name}.m1) (fun x => {p_name}.c - x) : ℚ) : ℝ) := by",
        f"          push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_left h1 hc",
        f"        exact add_le_add (ih (by omega)) hstep",
        f"    exact hL {n_sub} le_rfl",
        f"  have hB : (∑ k ∈ Finset.range {n_sub},",
        f"        (1 / (({p_name}.beta : ℝ) + (k : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub}) -",
        f"         1 / (({p_name}.beta : ℝ) + (k + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub})) *",
        f"        J1Real {p_name} {n_sub} (({p_name}.beta : ℝ) + (k + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub})) ≤",
        f"      ((((List.range {n_sub}).map fun (k : ℕ) =>",
        f"          (1 / ({p_name}.beta + (k : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"           1 / ({p_name}.beta + ((k : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U (k + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum : ℚ) : ℝ) := by",
        f"    have hL : ∀ m ≤ {n_sub},",
        f"        (∑ k ∈ Finset.range m,",
        f"          (1 / (({p_name}.beta : ℝ) + (k : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub}) -",
        f"           1 / (({p_name}.beta : ℝ) + (k + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub})) *",
        f"          J1Real {p_name} {n_sub} (({p_name}.beta : ℝ) + (k + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub})) ≤",
        f"        ((((List.range m).map fun (k : ℕ) =>",
        f"          (1 / ({p_name}.beta + (k : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"           1 / ({p_name}.beta + ((k : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U (k + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum : ℚ) : ℝ) := by",
        f"      intro m; induction m with",
        f"      | zero => intro _; simp",
        f"      | succ m ih =>",
        f"        intro hm",
        f"        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]",
        f"        have h1 := hJ1 (m + {n_sub}) (by omega)",
        f"        simp only [show ¬(m + {n_sub} < {n_sub}) by omega, ite_false, show m + {n_sub} - {n_sub} = m by omega] at h1",
        f"        have hpos1 : (0 : ℝ) < ({p_name}.beta : ℝ) + (m : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub} := by",
        f"          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; norm_num [{p_name}, p3Params]; positivity",
        f"        have hle12 : ({p_name}.beta : ℝ) + (m : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub} ≤",
        f"            ({p_name}.beta : ℝ) + (m + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub} := by",
        f"          norm_num [{p_name}, p3Params]; linarith",
        f"        have hc : (0 : ℝ) ≤ 1 / (({p_name}.beta : ℝ) + (m : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub}) -",
        f"            1 / (({p_name}.beta : ℝ) + (m + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub}) := by",
        f"          have := one_div_le_one_div_of_le hpos1 hle12; linarith",
        f"        have hstep : (1 / (({p_name}.beta : ℝ) + (m : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub}) -",
        f"              1 / (({p_name}.beta : ℝ) + (m + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub})) *",
        f"            J1Real {p_name} {n_sub} (({p_name}.beta : ℝ) + (m + 1 : ℝ) * (({p_name}.alpha : ℝ) - ({p_name}.beta : ℝ)) / {n_sub}) ≤",
        f"            (((1 / ({p_name}.beta + (m : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"               1 / ({p_name}.beta + ((m : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"              TBoundQ {p_name} {n_sub} (g{gname}I1U (m + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x) : ℚ) : ℝ) := by",
        f"          push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_left h1 hc",
        f"        exact add_le_add (ih (by omega)) hstep",
        f"    exact hL {n_sub} le_rfl",
        f"  have hcoef : (0 : ℝ) ≤ (568 / 1000 : ℝ) / ({p_name}.z : ℝ) := by norm_num [RampParams.z, {p_name}, p3Params]",
        f"  have hm := mul_le_mul_of_nonneg_left (add_le_add hA hB) hcoef",
        f"  rw [Rat.cast_mul, Rat.cast_add]",
        f"  have hzc : (((568 / 1000 : ℚ) / {p_name}.z : ℚ) : ℝ) = (568 / 1000 : ℝ) / ({p_name}.z : ℝ) := by push_cast; rfl",
        f"  rw [hzc]; simpa only [Nat.cast_ofNat] using hm",
        "",
        f"private def j2Q_{tag} (k : ℕ) : ℚ :=",
        f"  (2 * {p_name}.gamma + 1) * ((g{gname}I2Certs.getD (3 * k) (0, 0, 0, 0)).2.2.2 : ℚ) / 100000 +",
        f"  |1 - {p_name}.eta| * ((g{gname}I2Certs.getD (3 * k + 1) (0, 0, 0, 0)).2.2.2 : ℚ) / 100000 +",
        f"  {p_name}.eta * ((g{gname}I2Certs.getD (3 * k + 2) (0, 0, 0, 0)).2.2.2 : ℚ) / 100000",
        "",
        f"private lemma strip_{tag}_I2_le : I2Real {p_name} {n_sub} ≤",
        f"    (((568 / 1000 : ℚ) *",
        f"      (((List.range {n_sub}).map fun (k : ℕ) => ((((k : ℚ) + 1) / {n_sub}) ^ 2 - ((k : ℚ) / {n_sub}) ^ 2) / 2 * j2Q_{tag} k).sum +",
        f"       ((List.range {n_sub}).map fun (k : ℕ) => (((g{gname}I2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_{tag} (k + {n_sub})).sum) : ℚ) : ℝ) := by",
        f"  have hJ2 : ∀ (k : ℕ), k < {2 * n_sub} →",
        f"      let tQ : ℚ := if k < {n_sub} then ((k : ℚ) + 1) / {n_sub}",
        f"                    else 1 + ((k - {n_sub} : ℕ) + 1 : ℚ) * ({p_name}.beta - 1) / {n_sub}",
        f"      J2Real {p_name} (tQ : ℝ) ≤ (j2Q_{tag} k : ℝ) := by",
        f"    intro k hk tQ",
        f"    have hU := fun j (hj : j < 3) =>",
        f"      g{gname}_U2_le {p_name} (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params])",
        f"        (by norm_num [{p_name}, p3Params]) (by norm_num [{p_name}, p3Params])",
        f"        (by norm_num [{p_name}, p3Params]) k j hk hj",
        f"    have h0 := hU 0 (by omega); have h1 := hU 1 (by omega); have h2 := hU 2 (by omega)",
        f"    simp only [↓reduceIte, Nat.add_zero] at h0",
        f"    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1",
        f"    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h2",
        f"    unfold J2Real j2Q_{tag}; push_cast",
        f"    have hc0 : (0 : ℝ) ≤ 2 * ({p_name}.gamma : ℝ) + 1 := by norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, {p_name}, p3Params]",
        f"    have hc1 : (0 : ℝ) ≤ |1 - ({p_name}.eta : ℝ)| := abs_nonneg _",
        f"    have hc2 : (0 : ℝ) ≤ ({p_name}.eta : ℝ) := by norm_num [RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"    dsimp only [tQ] at h0 h1 h2 ⊢; push_cast at h0 h1 h2",
        f"    linarith [mul_le_mul_of_nonneg_left h0 hc0, mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2]",
        f"  have hJ2nn : ∀ (k : ℕ), k < {n_sub} → 0 ≤ J2Real {p_name} (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) := by",
        f"    intro k hk; unfold J2Real UReal",
        f"    have hc0 : (0 : ℝ) ≤ 2 * ({p_name}.gamma : ℝ) + 1 := by norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, {p_name}, p3Params]",
        f"    have hc1 : (0 : ℝ) ≤ |1 - ({p_name}.eta : ℝ)| := abs_nonneg _",
        f"    have hc2 : (0 : ℝ) ≤ ({p_name}.eta : ℝ) := by norm_num [RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"    have hB : ({p_name}.B : ℝ) = 3738 / 10000 := by norm_num [{p_name}, p3Params]",
        f"    have hC : ({p_name}.C : ℝ) = 4065 / 10000 := by norm_num [{p_name}, p3Params]",
        f"    have hA : ({p_name}.A : ℝ) = 43 / 100 := by norm_num [{p_name}, p3Params]",
        f"    have hrp : ({p_name}.rp : ℝ) = 7 / 1000 := by norm_num [{p_name}, p3Params]",
        f"    have hz : ({p_name}.z : ℝ) = 697 / 30000 := by norm_num [RampParams.z, {p_name}, p3Params]",
        f"    have hbe : ({p_name}.beta : ℝ) = ({beta_u} : ℝ) / 100 := by norm_num [{p_name}, p3Params]",
        f"    have hkq : (k : ℝ) + 1 ≤ {n_sub} := by exact_mod_cast hk",
        f"    have h0q : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k",
        f"    have ht_pos : (0 : ℝ) < max (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)",
        f"    have ht_ub : 1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub} ≤ ({beta_u} : ℝ) / 100 := by rw [hbe]; nlinarith",
        f"    have m0 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - (({p_name}.B : ℝ) + 2 * (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) * ({p_name}.z : ℝ))) / (2 * ({p_name}.z : ℝ) * max (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) 1)) (div_pos (by rw [hB, hz]; linarith) (by rw [hz]; positivity)))).le",
        f"    have m1 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - (({p_name}.C : ℝ) + ({p_name}.rp : ℝ) + 2 * (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) * ({p_name}.z : ℝ))) / (2 * ({p_name}.z : ℝ) * max (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) 1)) (div_pos (by rw [hC, hrp, hz]; linarith) (by rw [hz]; positivity)))).le",
        f"    have m2 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - (({p_name}.A : ℝ) + 2 * (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) * ({p_name}.z : ℝ))) / (2 * ({p_name}.z : ℝ) * max (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) 1)) (div_pos (by rw [hA, hz]; linarith) (by rw [hz]; positivity)))).le",
        f"    exact add_nonneg (add_nonneg (mul_nonneg hc0 m0) (mul_nonneg hc1 m1)) (mul_nonneg hc2 m2)",
        f"  unfold I2Real",
        f"  have hA : (∑ k ∈ Finset.range {n_sub}, ((((k : ℝ) + 1) / {n_sub}) ^ 2 - ((k : ℝ) / {n_sub}) ^ 2) / 2 *",
        f"        J2Real {p_name} (((k : ℝ) + 1) / {n_sub})) ≤",
        f"      ((((List.range {n_sub}).map fun (k : ℕ) => ((((k : ℚ) + 1) / {n_sub}) ^ 2 - ((k : ℚ) / {n_sub}) ^ 2) / 2 * j2Q_{tag} k).sum : ℚ) : ℝ) := by",
        f"    have hL : ∀ m ≤ {n_sub},",
        f"        (∑ k ∈ Finset.range m, ((((k : ℝ) + 1) / {n_sub}) ^ 2 - ((k : ℝ) / {n_sub}) ^ 2) / 2 *",
        f"          J2Real {p_name} (((k : ℝ) + 1) / {n_sub})) ≤",
        f"        ((((List.range m).map fun (k : ℕ) => ((((k : ℚ) + 1) / {n_sub}) ^ 2 - ((k : ℚ) / {n_sub}) ^ 2) / 2 * j2Q_{tag} k).sum : ℚ) : ℝ) := by",
        f"      intro m; induction m with",
        f"      | zero => intro _; simp",
        f"      | succ m ih =>",
        f"        intro hm",
        f"        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]",
        f"        have h1 := hJ2 m (by omega); simp only [show m < {n_sub} by omega, ite_true] at h1",
        f"        have hc : (0 : ℝ) ≤ ((((m : ℝ) + 1) / {n_sub}) ^ 2 - ((m : ℝ) / {n_sub}) ^ 2) / 2 := by",
        f"          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith",
        f"        have hstep : ((((m : ℝ) + 1) / {n_sub}) ^ 2 - ((m : ℝ) / {n_sub}) ^ 2) / 2 *",
        f"            J2Real {p_name} (((m : ℝ) + 1) / {n_sub}) ≤",
        f"            (((((m : ℚ) + 1) / {n_sub}) ^ 2 - ((m : ℚ) / {n_sub}) ^ 2) / 2 * j2Q_{tag} m : ℚ) := by",
        f"          push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_left h1 hc",
        f"        exact add_le_add (ih (by omega)) hstep",
        f"    exact hL {n_sub} le_rfl",
        f"  have hB : (∑ k ∈ Finset.range {n_sub},",
        f"        Real.log ((1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) /",
        f"                  (1 + (k : ℝ) * (({p_name}.beta : ℝ) - 1) / {n_sub})) *",
        f"        J2Real {p_name} (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub})) ≤",
        f"      ((((List.range {n_sub}).map fun (k : ℕ) => (((g{gname}I2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_{tag} (k + {n_sub})).sum : ℚ) : ℝ) := by",
        f"    have hL : ∀ m ≤ {n_sub},",
        f"        (∑ k ∈ Finset.range m,",
        f"          Real.log ((1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) /",
        f"                    (1 + (k : ℝ) * (({p_name}.beta : ℝ) - 1) / {n_sub})) *",
        f"          J2Real {p_name} (1 + ((k : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub})) ≤",
        f"        ((((List.range m).map fun (k : ℕ) => (((g{gname}I2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_{tag} (k + {n_sub})).sum : ℚ) : ℝ) := by",
        f"      intro m; induction m with",
        f"      | zero => intro _; simp",
        f"      | succ m ih =>",
        f"        intro hm",
        f"        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]",
        f"        have h1 := hJ2 (m + {n_sub}) (by omega)",
        f"        simp only [show ¬(m + {n_sub} < {n_sub}) by omega, ite_false, show m + {n_sub} - {n_sub} = m by omega] at h1",
        f"        have hlg := g{gname}_log_le m (by omega)",
        f"        have hbe : ({p_name}.beta : ℝ) = ({beta_u} : ℝ) / 100 := by norm_num [{p_name}, p3Params]",
        f"        rw [← hbe] at hlg",
        f"        have hlg_nn : (0 : ℝ) ≤ (((g{gname}I2Logs.getD m (0, 0, 0)).2.2 : ℚ) / 1000000 : ℝ) := by positivity",
        f"        have hstep : Real.log ((1 + ((m : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) /",
        f"              (1 + (m : ℝ) * (({p_name}.beta : ℝ) - 1) / {n_sub})) *",
        f"            J2Real {p_name} (1 + ((m : ℝ) + 1) * (({p_name}.beta : ℝ) - 1) / {n_sub}) ≤",
        f"            (((((g{gname}I2Logs.getD m (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_{tag} (m + {n_sub}) : ℚ) : ℝ) := by",
        f"          have h := (mul_le_mul_of_nonneg_right hlg (hJ2nn m (by omega))).trans",
        f"            (mul_le_mul_of_nonneg_left (by push_cast at h1 ⊢; exact h1) (by push_cast at hlg_nn ⊢; exact hlg_nn))",
        f"          push_cast at h ⊢; exact h",
        f"        exact add_le_add (ih (by omega)) hstep",
        f"    exact hL {n_sub} le_rfl",
        f"  have hm := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num : (0 : ℝ) ≤ 568 / 1000)",
        f"  rw [Rat.cast_mul, Rat.cast_add]",
        f"  have hcc : ((568 / 1000 : ℚ) : ℝ) = (568 / 1000 : ℝ) := by norm_num",
        f"  rw [hcc]; simpa only [Nat.cast_ofNat] using hm",
        "",
        f"private lemma strip_{tag}_I3_le : I3Real {p_name} ≤",
        f"    (((568 / 1000 : ℚ) *",
        f"      ((2 * {p_name}.gamma + 1) * min (151 / 100) ((g{gname}I3Cert.2.2.2 : ℚ) / 100000) * ({p_name}.z / {p_name}.r) +",
        f"       (|1 - {p_name}.eta| + {p_name}.eta) *",
        f"         ((73 / 100) * (1 + (g{gname}I3Log.2.2 : ℚ) / 1000000) + (151 / 100) * (693148 / 1000000))) : ℚ) : ℝ) := by",
        f"  have hu : UReal {p_name} (({p_name}.B : ℝ) + 3 * ({p_name}.z : ℝ)) 1 ≤ (g{gname}I3Cert.2.2.2 : ℝ) / 100000 := by",
        f"    have h := M0_le_of_check g{gname}I3Cert_ok",
        f"    unfold UReal",
        f"    rw [show (4998 / 10000 - (({p_name}.B : ℝ) + 3 * ({p_name}.z : ℝ))) / (2 * ({p_name}.z : ℝ) * 1) =",
        f"        (g{gname}I3Cert.1 : ℝ) / (g{gname}I3Cert.2.1 : ℝ) by norm_num [g{gname}I3Cert, RampParams.z, {p_name}, p3Params]]",
        f"    exact h",
        f"  have hlog : Real.log ((({p_name}.z : ℝ) / 2) / ({p_name}.rp : ℝ)) ≤ (g{gname}I3Log.2.2 : ℝ) / 1000000 := by",
        f"    have h := log12Hi4_le_of_check g{gname}I3Log_ok",
        f"    rw [show (({p_name}.z : ℝ) / 2) / ({p_name}.rp : ℝ) = (g{gname}I3Log.1 : ℝ) / (g{gname}I3Log.2.1 : ℝ) by",
        f"        norm_num [g{gname}I3Log, RampParams.z, {p_name}, p3Params]]",
        f"    exact h",
        f"  have hL1 : LReal ({p_name}.z : ℝ) ({p_name}.r : ℝ) = (({p_name}.z / {p_name}.r : ℚ) : ℝ) := by",
        f"    unfold LReal; rw [ite_eq_left (by norm_num [RampParams.z, {p_name}, p3Params])]; push_cast; ring",
        f"  have hL2 : LReal (({p_name}.z : ℝ) / 2) ({p_name}.rp : ℝ) ≤ 1 + (g{gname}I3Log.2.2 : ℝ) / 1000000 := by",
        f"    unfold LReal; rw [ite_eq_right (by norm_num [RampParams.z, {p_name}, p3Params])]; linarith",
        f"  have hLdiff : LReal ({p_name}.z : ℝ) ({p_name}.rp : ℝ) - LReal (({p_name}.z : ℝ) / 2) ({p_name}.rp : ℝ) = Real.log 2 := by",
        f"    unfold LReal",
        f"    rw [ite_eq_right (by norm_num [RampParams.z, {p_name}, p3Params]),",
        f"        ite_eq_right (by norm_num [RampParams.z, {p_name}, p3Params])]",
        f"    have hdiv : (({p_name}.z : ℝ) / ({p_name}.rp : ℝ)) = 2 * ((({p_name}.z : ℝ) / 2) / ({p_name}.rp : ℝ)) := by ring",
        f"    rw [hdiv, Real.log_mul (by norm_num) (by norm_num [RampParams.z, {p_name}, p3Params])]; ring",
        f"  have hL2_nn : 0 ≤ LReal (({p_name}.z : ℝ) / 2) ({p_name}.rp : ℝ) := by",
        f"    unfold LReal; rw [ite_eq_right (by norm_num [RampParams.z, {p_name}, p3Params])]",
        f"    linarith [Real.log_nonneg (by norm_num [RampParams.z, {p_name}, p3Params] : (1 : ℝ) ≤ (({p_name}.z : ℝ) / 2) / ({p_name}.rp : ℝ))]",
        f"  have hmin : min (16 * (1 - Real.log 2) ^ 2) (UReal {p_name} (({p_name}.B : ℝ) + 3 * ({p_name}.z : ℝ)) 1) ≤",
        f"      min (151 / 100 : ℝ) ((g{gname}I3Cert.2.2.2 : ℝ) / 100000) := min_le_min agm_const_lt.le hu",
        f"  have hm2 : M0 (3 / 2) * LReal (({p_name}.z : ℝ) / 2) ({p_name}.rp : ℝ) ≤",
        f"      (73 / 100 : ℝ) * (1 + (g{gname}I3Log.2.2 : ℝ) / 1000000) :=",
        f"    mul_le_mul M0_three_halves_lt.le hL2 hL2_nn (by norm_num)",
        f"  have hln2 := ln2_hi_lt; push_cast at hln2",
        f"  have hm3 : 16 * (1 - Real.log 2) ^ 2 * Real.log 2 ≤ (151 / 100 : ℝ) * (693148 / 1000000) :=",
        f"    mul_le_mul agm_const_lt.le hln2.le (Real.log_nonneg (by norm_num)) (by norm_num)",
        f"  unfold I3Real; rw [hL1, hLdiff]",
        f"  have hc1 : (0 : ℝ) ≤ (2 * ({p_name}.gamma : ℝ) + 1) * (({p_name}.z / {p_name}.r : ℚ) : ℝ) := by",
        f"    norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, RampParams.z, {p_name}, p3Params]",
        f"  have hc2 : (0 : ℝ) ≤ |1 - ({p_name}.eta : ℝ)| + ({p_name}.eta : ℝ) := by",
        f"    norm_num [RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"  have hm1 := mul_le_mul_of_nonneg_left hmin hc1",
        f"  have hm23 := mul_le_mul_of_nonneg_left (add_le_add hm2 hm3) hc2",
        f"  push_cast at hm1 hm23 ⊢; linarith",
        "",
        f"private def j1NumNat_{tag} (us : List ℕ) : ℕ :=",
        f"  {n_sub * (c_num * 10 - 3738 + r_u)} * us.getD 0 0 +",
        f"  327 * ((List.range {n_sub}).map fun k => us.getD (k + 1) 0).sum +",
        f"  {n_sub * (c_num * 10 - 4065)} * us.getD {n_sub + 1} 0",
        "",
        f"private lemma tboundQ_J1_eq_{tag} (us : List ℕ) :",
        f"    TBoundQ {p_name} {n_sub} us (2 * {p_name}.m1) (fun x => {p_name}.c - x) =",
        f"    (j1NumNat_{tag} us : ℚ) / {10000 * n_sub * 100000} := by",
        f"  unfold TBoundQ j1NumNat_{tag}",
        f"  have h0 : 2 * {p_name}.m1 - ({p_name}.c - tPt {p_name} {n_sub} 0) = ({c_num * 10 - 3738 + r_u} : ℚ) / 10000 := by",
        f"    norm_num [RampParams.m1, RampParams.b2, tPt, {p_name}, p3Params]",
        f"  have hC : {p_name}.c - {p_name}.C = ({c_num * 10 - 4065} : ℚ) / 10000 := by",
        f"    norm_num [{p_name}, p3Params]",
        f"  have hstep : ∀ k : ℕ, ({p_name}.c - tPt {p_name} {n_sub} k) - ({p_name}.c - tPt {p_name} {n_sub} (k + 1)) =",
        f"      (327 : ℚ) / {10000 * n_sub} := by",
        f"    intro k; unfold tPt",
        f"    have hB : {p_name}.B = 3738 / 10000 := by norm_num [{p_name}, p3Params]",
        f"    have hC' : {p_name}.C = 4065 / 10000 := by norm_num [{p_name}, p3Params]",
        f"    rw [hB, hC']; push_cast; ring",
        f"  have hsum : ∀ l : List ℕ,",
        f"      (l.map fun k => (({p_name}.c - tPt {p_name} {n_sub} k) - ({p_name}.c - tPt {p_name} {n_sub} (k + 1))) *",
        f"        ((us.getD (k + 1) 0 : ℚ) / 100000)).sum =",
        f"      (327 : ℚ) / {10000 * n_sub * 100000} * (((l.map fun k => us.getD (k + 1) 0).sum : ℕ) : ℚ) := by",
        f"    intro l; induction l with",
        f"    | nil => simp",
        f"    | cons a l ih => simp only [List.map_cons, List.sum_cons, hstep a, ih]; push_cast; ring",
        f"  dsimp only; rw [h0, hC, hsum (List.range {n_sub})]; push_cast; ring",
        "",
        f"private def j2Nat_{tag} (k : ℕ) : ℕ :=",
        f"  {C0_n} * (g{gname}I2Certs.getD (3 * k) (0, 0, 0, 0)).2.2.2 +",
        f"  {C1_n} * (g{gname}I2Certs.getD (3 * k + 1) (0, 0, 0, 0)).2.2.2 +",
        f"  {C2_n} * (g{gname}I2Certs.getD (3 * k + 2) (0, 0, 0, 0)).2.2.2",
        "",
        f"private lemma j2Q_eq_{tag} (k : ℕ) : j2Q_{tag} k = (j2Nat_{tag} k : ℚ) / {100000 * D_ge} := by",
        f"  unfold j2Q_{tag} j2Nat_{tag}",
        f"  have hc0 : 2 * {p_name}.gamma + 1 = ({C0_n} : ℚ) / {D_ge} := by",
        f"    norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, {p_name}, p3Params]",
        f"  have hc1 : |1 - {p_name}.eta| = ({C1_n} : ℚ) / {D_ge} := by",
        f"    norm_num [RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"  have hc2 : {p_name}.eta = ({C2_n} : ℚ) / {D_ge} := by",
        f"    norm_num [RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"  rw [hc0, hc1, hc2]; push_cast; ring",
        "",
        f"private def s1bUbs_{tag} : List ℕ := {s1b_ubs_lean}",
        "",
        f"set_option maxRecDepth 4096 in",
        f"private lemma s1bUbs_{tag}_ok : (List.range {n_sub}).all (fun k =>",
        f"    decide ((({alpha_u - beta_u} * 100 * {n_sub}) * j1NumNat_{tag} (g{gname}I1U (k + {n_sub})) * {10**10}) ≤",
        f"      s1bUbs_{tag}.getD k 0 * ({beta_u * n_sub} + k * {alpha_u - beta_u}) *",
        f"        ({beta_u * n_sub} + (k + 1) * {alpha_u - beta_u}) * {10000 * n_sub * 100000})) = true := by decide",
        "",
        f"private lemma strip_{tag}_I0Q_le :",
        f"    (568 / 1000 : ℚ) / ({p_name}.alpha * {p_name}.z) ^ 2 * TBoundQ {p_name} {n_sub} g{gname}I0U {p_name}.H1 {p_name}.H2 ≤",
        f"    ({i0_ub_n} : ℚ) / 1000000 := by",
        f"  have hmid : ∀ l : List ℕ, (∀ k ∈ l, k < {n_sub}) →",
        f"      (l.map fun k => ({p_name}.H2 (tPt {p_name} {n_sub} k) - {p_name}.H2 (tPt {p_name} {n_sub} (k + 1))) *",
        f"        ((g{gname}I0U.getD (k + 1) 0 : ℚ) / 100000)).sum =",
        f"      (((l.map fun k => ({(2 * c_num * 10 - 7476) * n_sub} - (2 * k + 1) * 327) * 327 * g{gname}I0U.getD (k + 1) 0).sum : ℕ) : ℚ) /",
        f"        {2 * (10000 * n_sub) ** 2 * 100000} := by",
        f"    intro l; induction l with",
        f"    | nil => intro _; simp",
        f"    | cons a l ih =>",
        f"      intro hl",
        f"      have ha : a < {n_sub} := hl a (by simp)",
        f"      have hd : max (0 : ℚ) {p_name}.Dramp = 0 := by",
        f"        norm_num [RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, {p_name}, p3Params]",
        f"      have hsub_nat : (2 * a + 1) * 327 ≤ {(2 * c_num * 10 - 7476) * n_sub} := by omega",
        f"      have hdiff : {p_name}.H2 (tPt {p_name} {n_sub} a) - {p_name}.H2 (tPt {p_name} {n_sub} (a + 1)) =",
        f"          ((({(2 * c_num * 10 - 7476) * n_sub} - (2 * a + 1) * 327) * 327 : ℕ) : ℚ) / {2 * (10000 * n_sub) ** 2} := by",
        f"        unfold RampParams.H2 tPt; rw [hd, Nat.cast_mul, Nat.cast_sub hsub_nat]",
        f"        have hB : {p_name}.B = 3738 / 10000 := by norm_num [{p_name}, p3Params]",
        f"        have hC : {p_name}.C = 4065 / 10000 := by norm_num [{p_name}, p3Params]",
        f"        have hc : {p_name}.c = {c_num} / 1000 := by norm_num [{p_name}, p3Params]",
        f"        rw [hB, hC, hc]; push_cast; ring",
        f"      simp only [List.map_cons, List.sum_cons, hdiff, ih (fun k hk => hl k (by simp [hk]))]",
        f"      push_cast; ring",
        f"  unfold TBoundQ",
        f"  rw [hmid (List.range {n_sub}) (fun k hk => List.mem_range.mp hk)]",
        f"  have hmid_val : ((List.range {n_sub}).map fun k => ({(2 * c_num * 10 - 7476) * n_sub} - (2 * k + 1) * 327) * 327 * g{gname}I0U.getD (k + 1) 0).sum = {i0_mid_nat} := by decide",
        f"  have hu0 : g{gname}I0U.getD 0 0 = {g['i0'][0][3]} := by decide",
        f"  have huA : g{gname}I0U.getD {n_sub + 1} 0 = {g['i0'][n_sub + 1][3]} := by decide",
        f"  rw [hmid_val, hu0, huA]",
        f"  norm_num [RampParams.H1, RampParams.H2, RampParams.Dramp, RampParams.eta, RampParams.m1,",
        f"    RampParams.b2, RampParams.b3, RampParams.b4, RampParams.z, tPt, {p_name}, p3Params]",
        "",
        f"set_option maxRecDepth 4096 in",
        f"private lemma strip_{tag}_I1Q_le :",
        f"    (568 / 1000 : ℚ) / {p_name}.z *",
        f"      (((List.range {n_sub}).map fun (k : ℕ) => ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum +",
        f"       ((List.range {n_sub}).map fun (k : ℕ) =>",
        f"          (1 / ({p_name}.beta + (k : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"           1 / ({p_name}.beta + ((k : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U (k + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum) ≤",
        f"    ({i1_ub_n} : ℚ) / 1000000 := by",
        f"  have hsA : ((List.range {n_sub}).map fun (k : ℕ) => ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"        TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum =",
        f"      (100 : ℚ) / {beta_u * n_sub * 10000 * n_sub * 100000} *",
        f"        (((List.range {n_sub}).map fun k => j1NumNat_{tag} (g{gname}I1U k)).sum : ℕ) := by",
        f"    have hc : ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 = (100 : ℚ) / {beta_u * n_sub} := by",
        f"      norm_num [{p_name}, p3Params]",
        f"    have : ∀ l : List ℕ, (l.map fun k => ({p_name}.beta / {n_sub}) / {p_name}.beta ^ 2 *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U k) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum =",
        f"        (100 : ℚ) / {beta_u * n_sub * 10000 * n_sub * 100000} * ((l.map fun k => j1NumNat_{tag} (g{gname}I1U k)).sum : ℕ) := by",
        f"      intro l; induction l with",
        f"      | nil => simp",
        f"      | cons a l ih => rw [List.map_cons, List.sum_cons, ih, hc, tboundQ_J1_eq_{tag}, List.map_cons, List.sum_cons, Nat.cast_add]; ring",
        f"    exact this (List.range {n_sub})",
        f"  have hsA_val : ((List.range {n_sub}).map fun k => j1NumNat_{tag} (g{gname}I1U k)).sum = {s1a_nat} := by decide",
        f"  have hsB : ((List.range {n_sub}).map fun (k : ℕ) =>",
        f"        (1 / ({p_name}.beta + (k : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"         1 / ({p_name}.beta + ((k : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"        TBoundQ {p_name} {n_sub} (g{gname}I1U (k + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum ≤",
        f"      (((List.range {n_sub}).map fun k => s1bUbs_{tag}.getD k 0).sum : ℕ) / {10**10} := by",
        f"    have hall := List.all_eq_true.mp s1bUbs_{tag}_ok",
        f"    have hL : ∀ l : List ℕ, (∀ k ∈ l, k < {n_sub}) →",
        f"        (l.map fun (k : ℕ) =>",
        f"          (1 / ({p_name}.beta + (k : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"           1 / ({p_name}.beta + ((k : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) *",
        f"          TBoundQ {p_name} {n_sub} (g{gname}I1U (k + {n_sub})) (2 * {p_name}.m1) (fun x => {p_name}.c - x)).sum ≤",
        f"        ((l.map fun k => s1bUbs_{tag}.getD k 0).sum : ℕ) / {10**10} := by",
        f"      intro l; induction l with",
        f"      | nil => intro _; simp",
        f"      | cons a l ih =>",
        f"        intro hl",
        f"        have ha : a < {n_sub} := hl a (by simp)",
        f"        have hnat := of_decide_eq_true (hall a (List.mem_range.mpr ha))",
        f"        have hlo_pos : (0 : ℚ) < ({beta_u * n_sub} : ℚ) + (a : ℚ) * {alpha_u - beta_u} := by positivity",
        f"        have hhi_pos : (0 : ℚ) < ({beta_u * n_sub} : ℚ) + ((a : ℚ) + 1) * {alpha_u - beta_u} := by positivity",
        f"        have hcoef : (1 / ({p_name}.beta + (a : ℚ) * ({p_name}.alpha - {p_name}.beta) / {n_sub}) -",
        f"            1 / ({p_name}.beta + ((a : ℚ) + 1) * ({p_name}.alpha - {p_name}.beta) / {n_sub})) =",
        f"            ({(alpha_u - beta_u) * 100 * n_sub} : ℚ) / (({beta_u * n_sub} + (a : ℚ) * {alpha_u - beta_u}) * ({beta_u * n_sub} + ((a : ℚ) + 1) * {alpha_u - beta_u})) := by",
        f"          have hal : {p_name}.alpha = {alpha_u} / 100 := by norm_num [{p_name}, p3Params]",
        f"          have hbe : {p_name}.beta = {beta_u} / 100 := by norm_num [{p_name}, p3Params]",
        f"          rw [hal, hbe]; field_simp [hlo_pos.ne', hhi_pos.ne']; ring",
        f"        have hterm : ({(alpha_u - beta_u) * 100 * n_sub} : ℚ) / (({beta_u * n_sub} + (a : ℚ) * {alpha_u - beta_u}) * ({beta_u * n_sub} + ((a : ℚ) + 1) * {alpha_u - beta_u})) *",
        f"            ((j1NumNat_{tag} (g{gname}I1U (a + {n_sub})) : ℚ) / {10000 * n_sub * 100000}) ≤",
        f"            (s1bUbs_{tag}.getD a 0 : ℚ) / {10**10} := by",
        f"          have hq : ((({alpha_u - beta_u} * 100 * {n_sub}) * j1NumNat_{tag} (g{gname}I1U (a + {n_sub})) * {10**10} : ℕ) : ℚ) ≤",
        f"              ((s1bUbs_{tag}.getD a 0 * ({beta_u * n_sub} + a * {alpha_u - beta_u}) *",
        f"                ({beta_u * n_sub} + (a + 1) * {alpha_u - beta_u}) * {10000 * n_sub * 100000} : ℕ) : ℚ) := by exact_mod_cast hnat",
        f"          have hden_pos : (0 : ℚ) < ({beta_u * n_sub} + (a : ℚ) * {alpha_u - beta_u}) * ({beta_u * n_sub} + ((a : ℚ) + 1) * {alpha_u - beta_u}) * {10000 * n_sub * 100000} := by positivity",
        f"          rw [div_mul_div_comm, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < {10**10})]",
        f"          push_cast at hq ⊢; linarith",
        f"        rw [List.map_cons, List.sum_cons, hcoef, tboundQ_J1_eq_{tag}, List.map_cons, List.sum_cons, Nat.cast_add, add_div]",
        f"        exact add_le_add hterm (ih (fun k hk => hl k (by simp [hk])))",
        f"    exact hL (List.range {n_sub}) (fun k hk => List.mem_range.mp hk)",
        f"  have hsB_val : ((List.range {n_sub}).map fun k => s1bUbs_{tag}.getD k 0).sum = {s1b_sum_ub} := by decide",
        f"  rw [hsA, hsA_val]; rw [hsB_val] at hsB",
        f"  have hc_nn : (0 : ℚ) ≤ (568 / 1000 : ℚ) / {p_name}.z := by norm_num [RampParams.z, {p_name}, p3Params]",
        f"  calc (568 / 1000 : ℚ) / {p_name}.z * _ ≤",
        f"      (568 / 1000 : ℚ) / {p_name}.z * ((100 : ℚ) / {beta_u * n_sub * 10000 * n_sub * 100000} * {s1a_nat} + {s1b_sum_ub} / {10**10}) :=",
        f"        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsB) hc_nn",
        f"    _ ≤ ({i1_ub_n} : ℚ) / 1000000 := by norm_num [RampParams.z, {p_name}, p3Params]",
        "",
        f"private lemma strip_{tag}_I2Q_le :",
        f"    (568 / 1000 : ℚ) *",
        f"      (((List.range {n_sub}).map fun (k : ℕ) => ((((k : ℚ) + 1) / {n_sub}) ^ 2 - ((k : ℚ) / {n_sub}) ^ 2) / 2 * j2Q_{tag} k).sum +",
        f"       ((List.range {n_sub}).map fun (k : ℕ) => (((g{gname}I2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_{tag} (k + {n_sub})).sum) ≤",
        f"    ({i2_ub_n} : ℚ) / 1000000 := by",
        f"  have hsA : ∀ l : List ℕ, (l.map fun (k : ℕ) => ((((k : ℚ) + 1) / {n_sub}) ^ 2 - ((k : ℚ) / {n_sub}) ^ 2) / 2 * j2Q_{tag} k).sum =",
        f"      (((l.map fun k => (2 * k + 1) * j2Nat_{tag} k).sum : ℕ) : ℚ) / {2 * n_sub * n_sub * 100000 * D_ge} := by",
        f"    intro l; induction l with",
        f"    | nil => simp",
        f"    | cons a l ih => rw [List.map_cons, List.sum_cons, j2Q_eq_{tag}, ih, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring",
        f"  have hsB : ∀ l : List ℕ, (l.map fun (k : ℕ) => (((g{gname}I2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_{tag} (k + {n_sub})).sum =",
        f"      (((l.map fun k => (g{gname}I2Logs.getD k (0, 0, 0)).2.2 * j2Nat_{tag} (k + {n_sub})).sum : ℕ) : ℚ) / {1000000 * 100000 * D_ge} := by",
        f"    intro l; induction l with",
        f"    | nil => simp",
        f"    | cons a l ih => rw [List.map_cons, List.sum_cons, j2Q_eq_{tag}, ih, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]; ring",
        f"  rw [hsA (List.range {n_sub}), hsB (List.range {n_sub})]",
        f"  have hA_val : ((List.range {n_sub}).map fun k => (2 * k + 1) * j2Nat_{tag} k).sum = {s2a_nat} := by decide",
        f"  have hB_val : ((List.range {n_sub}).map fun k => (g{gname}I2Logs.getD k (0, 0, 0)).2.2 * j2Nat_{tag} (k + {n_sub})).sum = {s2b_nat} := by decide",
        f"  rw [hA_val, hB_val]; norm_num",
        "",
        f"private lemma strip_{tag}_I3Q_le :",
        f"    (568 / 1000 : ℚ) *",
        f"      ((2 * {p_name}.gamma + 1) * min (151 / 100) ((g{gname}I3Cert.2.2.2 : ℚ) / 100000) * ({p_name}.z / {p_name}.r) +",
        f"       (|1 - {p_name}.eta| + {p_name}.eta) *",
        f"         ((73 / 100) * (1 + (g{gname}I3Log.2.2 : ℚ) / 1000000) + (151 / 100) * (693148 / 1000000))) ≤",
        f"    ({i3_ub_n} : ℚ) / 1000000 := by",
        f"  norm_num [g{gname}I3Cert, g{gname}I3Log, RampParams.gamma, RampParams.m1, RampParams.b2,",
        f"    RampParams.eta, RampParams.b3, RampParams.b4, RampParams.z, {p_name}, p3Params]",
        "",
        f"theorem stripBoundReal_{tag}_lt : stripBoundReal {p_name} {n_sub} < ({strip_ub_n} : ℝ) / 1000000 := by",
        f"  have h0 := strip_{tag}_I0_le.trans (Rat.cast_le (K := ℝ).mpr strip_{tag}_I0Q_le)",
        f"  have h1 := strip_{tag}_I1_le.trans (Rat.cast_le (K := ℝ).mpr strip_{tag}_I1Q_le)",
        f"  have h2 := strip_{tag}_I2_le.trans (Rat.cast_le (K := ℝ).mpr strip_{tag}_I2Q_le)",
        f"  have h3 := strip_{tag}_I3_le.trans (Rat.cast_le (K := ℝ).mpr strip_{tag}_I3Q_le)",
        f"  have hIsum : I0Real {p_name} {n_sub} + I1Real {p_name} {n_sub} + I2Real {p_name} {n_sub} + I3Real {p_name} < ({isum_ub_n} : ℝ) / 1000 := by",
        f"    push_cast at h0 h1 h2 h3; norm_num at h0 h1 h2 h3; linarith",
        f"  unfold stripBoundReal",
        f"  have hcoef : (568 / 1000 : ℝ) ^ 2 / ({p_name}.d : ℝ) ^ 2 * ({p_name}.Jh : ℝ) =",
        f"      ({coef_strip_q.numerator} : ℝ) / {coef_strip_q.denominator} := by",
        f"    norm_num [RampParams.Jh, {p_name}, p3Params]",
        f"  rw [show (I0Real {p_name} {n_sub} + I1Real {p_name} {n_sub} + I2Real {p_name} {n_sub} + I3Real {p_name}) *",
        f"      (568 / 1000 : ℝ) ^ 2 / ({p_name}.d : ℝ) ^ 2 * ({p_name}.Jh : ℝ) =",
        f"      (I0Real {p_name} {n_sub} + I1Real {p_name} {n_sub} + I2Real {p_name} {n_sub} + I3Real {p_name}) *",
        f"      ((568 / 1000 : ℝ) ^ 2 / ({p_name}.d : ℝ) ^ 2 * ({p_name}.Jh : ℝ)) by ring, hcoef]; linarith",
        "",
        "end ChenPosV2",
    ]
    # Verify exact `isum_ub_n` bound implies `strip_ub_n`!
    assert strip_from_isum < Fraction(strip_ub_n, 1_000_000)
    assert Fraction(i0_ub_n + i1_ub_n + i2_ub_n + i3_ub_n, 10**6) < Fraction(isum_ub_n, 1000)
    (LEAN_DIR / f"{mod_name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return Fraction(strip_ub_n, 1_000_000), mod_name


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--nsub", type=int, default=10)
    ap.add_argument("--max-rets", type=int, default=320)
    args = ap.parse_args()
    n_sub = args.nsub

    # 1. Generate MidV2 chunks for p = 3, 5, 7, all_odd (M = 1000)
    mid_mods: list[str] = []
    mid_ubs: dict[str, Fraction] = {}
    mid_stats: dict[str, tuple[int, int, int]] = {}
    for tag, p_ch, c_num in [("P3", 3, 492), ("P5", 5, 482), ("P7", 7, 476), ("AllOdd", None, 460)]:
        tot_u, mods, ret, l66 = gen_mid_for_tag(tag, p_ch, c_num, max_rets_per_chunk=args.max_rets)
        ub_1e6 = (tot_u + 10**6 - 1) // 10**6
        mid_ubs[tag] = Fraction(ub_1e6, 1_000_000)
        mid_mods.extend(mods)
        mid_stats[tag] = (tot_u, ret, l66)
        print(f"MidV2 {tag:6s}: ret={ret:4d}, l6674_del={l66:5d}, totalU={tot_u} (ub={ub_1e6/1e6:.6f}), files={len(mods)}")

    # 2. Generate shared AppStripV2 geometries (A: p=3,5,7; B: all_odd)
    gA, gA_mod = gen_appstrip_geom("A", 160, 112, n_sub, "p3Params", 343, 1944)
    gB, gB_mod = gen_appstrip_geom("B", 170, 115, n_sub, "allOddParams", 336, 1905)
    print(f"AppStripV2 n_sub={n_sub}: GeomA I1={len(gA['i1'])}, GeomB I1={len(gB['i1'])}")

    # 3. Generate AppStripV2 bound files for p = 3, 5, 7, all_odd
    strip_mods: list[str] = []
    strip_ubs: dict[str, Fraction] = {}
    for tag, pname, gname, g, c_f, r_f, l0_f in [
        ("P3", "p3Params", "A", gA, Fraction(492, 1000), Fraction(343, 10000), Fraction(1944, 10000)),
        ("P5", "p5Params", "A", gA, Fraction(482, 1000), Fraction(343, 10000), Fraction(1944, 10000)),
        ("P7", "p7Params", "A", gA, Fraction(476, 1000), Fraction(343, 10000), Fraction(1944, 10000)),
        ("AllOdd", "allOddParams", "B", gB, Fraction(460, 1000), Fraction(336, 10000), Fraction(1905, 10000)),
    ]:
        ub, smod = gen_appstrip_bound_file(tag, pname, gname, g, c_f, r_f, l0_f)
        strip_ubs[tag] = ub
        strip_mods.append(smod)
        lb = 1 - 2 * (Fraction(1, 1_000_000) + mid_ubs[tag] + ub)
        print(f"StripV2 {tag:6s}: strip_ub={float(ub):.6f}, mid_ub={float(mid_ubs[tag]):.6f}, LB={float(lb):.6f}")

    # 4. Generate MasterClosureV2.lean
    lbs = {
        tag: math.floor((1 - 2 * (Fraction(1, 1_000_000) + mid_ubs[tag] + strip_ubs[tag])) * 10000)
        for tag in ("P3", "P5", "P7", "AllOdd")
    }
    print("Headline floors (1e-4):", lbs)
    mlines = [
        "import ChenPosV2.SmallMarksV2",
        "import ChenPosV2.MidV2P3Total",
        "import ChenPosV2.MidV2P5Total",
        "import ChenPosV2.MidV2P7Total",
        "import ChenPosV2.MidV2AllOddTotal",
        "import ChenPosV2.AppStripV2P3",
        "import ChenPosV2.AppStripV2P5",
        "import ChenPosV2.AppStripV2P7",
        "import ChenPosV2.AppStripV2AllOdd",
        "import ChenPosV2.RampV2Integral",
        "import ChenPosV2.L3810Lemma",
        "",
        "/-!",
        "# Master Positivity Closure — ChenPosV2 (`M = 1000`, `L6674`, `h₀ = 0.496`, `b₀ = 0.2495`) (Author: nap)",
        "Upgrades `ChenPos` (`22/125 = 0.176`) by `4.0x–5.2x` in pure Lean 4.36.0:",
        f"- `p = 3`: `>= {lbs['P3']}/10000` (`{mid_stats['P3'][1]}` retained, `{mid_stats['P3'][2]}` L6674-deleted)",
        f"- `p = 5`: `>= {lbs['P5']}/10000` (`{mid_stats['P5'][1]}` retained, `{mid_stats['P5'][2]}` L6674-deleted)",
        f"- `p = 7`: `>= {lbs['P7']}/10000` (`{mid_stats['P7'][1]}` retained, `{mid_stats['P7'][2]}` L6674-deleted)",
        f"- `all odd p >= 3`: `>= {lbs['AllOdd']}/10000` (`{mid_stats['AllOdd'][1]}` retained, `{mid_stats['AllOdd'][2]}` L6674-deleted)",
        "Plus `master_v2_of_budgets` keeping Part II analytic error budgets explicit (`[T]` vs `[T*]`).",
        "-/",
        "",
        "namespace ChenPosV2",
        "",
        "private lemma closure_of_bounds (pChar : Option ℕ) (p : RampParams) (nSub : ℕ) (cNum : ℕ) (target midUb stripUb : ℚ)",
        "    (_hc_eq : p.c = (cNum : ℚ) / 1000) (hc0 : 0 ≤ p.c) (hc1 : p.c ≤ 492 / 1000)",
        "    (hM : midSumQ pChar cNum < midUb) (hS : stripBoundReal p nSub < (stripUb : ℝ))",
        "    (htgt : target ≤ 1 - 2 * (1 / 1000000 + midUb + stripUb)) :",
        "    (target : ℝ) ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p.c + (midSumQ pChar cNum : ℝ) + stripBoundReal p nSub) := by",
        "  have hL := low_ub_real_lt hc0 hc1",
        "  have hMr : (midSumQ pChar cNum : ℝ) < (midUb : ℝ) := Rat.cast_lt.mpr hM",
        "  have htr : (target : ℝ) ≤ 1 - 2 * (1 / 1000000 + (midUb : ℝ) + (stripUb : ℝ)) := by",
        "    have := Rat.cast_le (K := ℝ).mpr htgt; push_cast at this; exact this",
        "  linarith",
        "",
        f"/-- Certified `p = 3` positivity core: `≥ {lbs['P3']}/10000` (`> 0.92`). -/",
        f"theorem master_v2_p3 :",
        f"    ({lbs['P3']} : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p3Params.c + (midSumQ (some 3) 492 : ℝ) + stripBoundReal p3Params {n_sub}) := by",
        f"  have h := closure_of_bounds (some 3) p3Params {n_sub} 492 ({lbs['P3']} / 10000)",
        f"    ({int(mid_ubs['P3'] * 1000000)} / 1000000) ({int(strip_ubs['P3'] * 1000000)} / 1000000)",
        f"    (by norm_num [p3Params]) (by norm_num [p3Params]) (by norm_num [p3Params])",
        f"    midSumQ_P3_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_P3_lt) (by norm_num)",
        f"  simpa only [Rat.cast_div, Rat.cast_ofNat] using h",
        "",
        f"/-- Certified `p = 5` positivity core: `≥ {lbs['P5']}/10000` (`> 0.82`). -/",
        f"theorem master_v2_p5 :",
        f"    ({lbs['P5']} : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p5Params.c + (midSumQ (some 5) 482 : ℝ) + stripBoundReal p5Params {n_sub}) := by",
        f"  have h := closure_of_bounds (some 5) p5Params {n_sub} 482 ({lbs['P5']} / 10000)",
        f"    ({int(mid_ubs['P5'] * 1000000)} / 1000000) ({int(strip_ubs['P5'] * 1000000)} / 1000000)",
        f"    (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])",
        f"    midSumQ_P5_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_P5_lt) (by norm_num)",
        f"  simpa only [Rat.cast_div, Rat.cast_ofNat] using h",
        "",
        f"/-- Certified `p = 7` positivity core: `≥ {lbs['P7']}/10000` (`> 0.79`). -/",
        f"theorem master_v2_p7 :",
        f"    ({lbs['P7']} : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p7Params.c + (midSumQ (some 7) 476 : ℝ) + stripBoundReal p7Params {n_sub}) := by",
        f"  have h := closure_of_bounds (some 7) p7Params {n_sub} 476 ({lbs['P7']} / 10000)",
        f"    ({int(mid_ubs['P7'] * 1000000)} / 1000000) ({int(strip_ubs['P7'] * 1000000)} / 1000000)",
        f"    (by norm_num [p7Params, p3Params]) (by norm_num [p7Params, p3Params]) (by norm_num [p7Params, p3Params])",
        f"    midSumQ_P7_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_P7_lt) (by norm_num)",
        f"  simpa only [Rat.cast_div, Rat.cast_ofNat] using h",
        "",
        f"/-- Certified uniform all-odd `p ≥ 3` positivity core: `≥ {lbs['AllOdd']}/10000` (`> 0.70`). -/",
        f"theorem master_v2_all_odd :",
        f"    ({lbs['AllOdd']} : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal allOddParams.c + (midSumQ none 460 : ℝ) + stripBoundReal allOddParams {n_sub}) := by",
        f"  have h := closure_of_bounds none allOddParams {n_sub} 460 ({lbs['AllOdd']} / 10000)",
        f"    ({int(mid_ubs['AllOdd'] * 1000000)} / 1000000) ({int(strip_ubs['AllOdd'] * 1000000)} / 1000000)",
        f"    (by norm_num [allOddParams]) (by norm_num [allOddParams]) (by norm_num [allOddParams])",
        f"    midSumQ_AllOdd_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_AllOdd_lt) (by norm_num)",
        f"  simpa only [Rat.cast_div, Rat.cast_ofNat] using h",
        "",
        "/-- Explicit conditional wrapper separating `[T]` Lean certificates from `[T*]` Part II analytic error budgets. -/",
        "theorem master_v2_of_budgets {pChar : Option ℕ} {p : RampParams} {nSub cNum : ℕ} {target : ℝ}",
        "    {lowErr midErr stripErr : ℝ}",
        "    (hCore : target ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p.c + (midSumQ pChar cNum : ℝ) + stripBoundReal p nSub))",
        "    (hL : lowErr ≤ 2 * (D4ub : ℝ) * WubReal p.c)",
        "    (hM : midErr ≤ (midSumQ pChar cNum : ℝ))",
        "    (hS : stripErr ≤ stripBoundReal p nSub) :",
        "    target ≤ 1 - 2 * (lowErr + midErr + stripErr) := by",
        "  linarith",
        "",
        "/-- Exact gain over `ChenPos` v1 baseline (`22/125 = 0.176`). -/",
        f"theorem master_v2_gains_over_v1 :",
        f"    (5 : ℚ) * (22 / 125) < {lbs['P3']} / 10000 ∧",
        f"    (47 / 10 : ℚ) * (22 / 125) < {lbs['P5']} / 10000 ∧",
        f"    (449 / 100 : ℚ) * (22 / 125) < {lbs['P7']} / 10000 ∧",
        f"    (398 / 100 : ℚ) * (22 / 125) < {lbs['AllOdd']} / 10000 := by",
        "  norm_num",
        "",
        "end ChenPosV2",
    ]
    (LEAN_DIR / "MasterClosureV2.lean").write_text("\n".join(mlines) + "\n", encoding="utf-8", newline="\n")

    # 5. Root ChenPosV2.lean
    reused = [
        "PatternCore", "PatternSmall", "PatternWH", "PatternUnion", "PatternW",
        "LogBounds", "LogAux", "SelbergG0", "AppStripCheck", "EqualDegCore", "EqualDegRow",
    ]
    all_mods = (
        reused
        + ["L3810Lemma", "SmallMarksV2", "RampV2Defs", "RampV2Integral", "MidRectV2Defs", "MidRectV2Sound"]
        + mid_mods
        + ["AppStripV2Defs", gA_mod, gB_mod]
        + strip_mods
        + ["MasterClosureV2"]
    )
    rlines = [f"import ChenPosV2.{m}" for m in all_mods] + [
        "",
        "/-!",
        "# ChenPosV2 Root Module (Author: nap)",
        "Standalone Lean 4.36.0 + Mathlib `fc4f59e5` formalization upgrading `ChenPos`",
        f"(`22/125 = 0.176`) to `p = 3 >= {lbs['P3']}/10000`, `p = 5 >= {lbs['P5']}/10000`,",
        f"`p = 7 >= {lbs['P7']}/10000`, `all odd p >= 3 >= {lbs['AllOdd']}/10000`,",
        "plus our self-contained `L3808-3812` Replacement Lemma (`L3810Lemma.lean`).",
        "Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero RH/GRH imports.",
        "-/",
    ]
    (LEAN_DIR.parent / "ChenPosV2.lean").write_text("\n".join(rlines) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {len(all_mods)} submodules + ChenPosV2.lean")


if __name__ == "__main__":
    main()
