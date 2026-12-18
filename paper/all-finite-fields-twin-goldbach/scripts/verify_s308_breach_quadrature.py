"""Exact zero-float verification certificate for the S308 breach-upgraded odd-F_q bounds.

Python 3.14, standard library ONLY. Strictly zero floats, zero complex numbers,
and zero true-division (ast.Div) operators, enforced by an AST self-audit.
Uses the exact rational outer Riemann quadrature engine of verify_merged_clean_bounds.py
with the now unconditionally proved S308 breach triangle Delta_breach* = {14u+8v>9, u+6v>3}
(exact area 1/6384, proved by verify_s308_scout12_master.py).

Run with:
    py -3.14 -I -B verify_s308_breach_quadrature.py
    py -3.14 -I -B verify_s308_breach_quadrature.py --reverse
Both runs exit 0 and produce byte-identical stdout.
"""
import ast
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

if sys.version_info[:2] != (3, 14) or not __debug__:
    raise SystemExit("Run under Python 3.14 with assertions enabled (no -O)")

SOURCE = Path(__file__).read_bytes()
TREE = ast.parse(SOURCE)
for node in ast.walk(TREE):
    assert not (isinstance(node, ast.Constant) and type(node.value) in (float, complex))
    assert not isinstance(node, ast.Div)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
        assert not (isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        assert node.func.id not in {"float", "complex", "eval", "exec", "pow"}
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        mods = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
        assert all(m not in {"numpy", "scipy", "decimal", "mpmath"} for m in mods)

REVERSE = sys.argv[1:] == ["--reverse"]
assert REVERSE or not sys.argv[1:]

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_merged_clean_bounds as base

Z = F(0)


def order(seq):
    return reversed(seq) if REVERSE else iter(seq)


def main():
    # 1. Exact rational geometry of Delta_breach* and S309 combined unconditional core
    v1 = (F(7, 18), F(4, 9))
    v2 = (F(15, 38), F(33, 76))
    v3 = (F(3, 7), F(3, 7))
    area_breach = abs((v2[0] - v1[0]) * (v3[1] - v1[1]) - (v3[0] - v1[0]) * (v2[1] - v1[1])) * F(1, 2)
    assert area_breach == F(1, 6384)
    penetration = 5 * v2[1] + 2 * v2[0] - 3
    assert penetration == F(-3, 76)

    # S309 combined unconditional half-triangle core vertices (0 <= e1 <= e2 <= 1/2)
    s309_verts = (
        (F(0), F(0)),
        (F(0), F(1, 2)),
        (F(1, 3), F(1, 2)),
        (F(7, 19), F(9, 19)),
        (F(19, 49), F(23, 49)),
        (F(3, 7), F(3, 7)),
    )
    shoelace = F(0)
    for idx in range(len(s309_verts)):
        x1, y1 = s309_verts[idx]
        x2, y2 = s309_verts[(idx + 1) % len(s309_verts)]
        shoelace += x1 * y2 - x2 * y1
    s309_half_area = abs(shoelace) * F(1, 2)
    assert s309_half_area == F(4667, 39102)
    assert F(1, 4) - s309_half_area == F(10217, 78204)

    # 2. Exact rational outer Riemann quadrature WITH unconditionally proved S308 Delta_breach*
    knots12 = [F(1, 3) + F(m, 288) for m in range(13)]
    phis12_C = [
        F(x, 1000000)
        for x in (570880, 118350, 44124, 16143, 202, -10564, -13591, -15292, -15627, -14926, -13511, -12212, -10858)
    ]
    a12_C, b12_C = F(385053, 1000000), F(1476763, 10000000)
    phis12_L = [
        F(x, 1000000)
        for x in (557405, 115149, 42607, 15256, -340, -10749, -13635, -15220, -15469, -14712, -13271, -11964, -10558)
    ]
    a12_L, b12_L = F(384491, 1000000), F(1472549, 10000000)

    tasks = [
        ("univ_poly_768x192", lambda: base.eval_pwl_exact(Z, a12_C, b12_C, knots12, phis12_C, use_211b=True, use_log=False, NX=768, NY=192)),
        ("univ_log_768x192", lambda: base.eval_pwl_exact(Z, a12_L, b12_L, knots12, phis12_L, use_211b=True, use_log=True, NX=768, NY=192)),
        ("p5_5_21_A1_log_384x96", lambda: base.eval_p57_exact(F(5, 21), F(37756, 100000), F(1421337, 10000000), F(383, 1000), "A1", use_211b=True, use_log=True)[0]),
        ("p7_7_43_A1_log_384x96", lambda: base.eval_p57_exact(F(7, 43), F(37943, 100000), F(1434807, 10000000), F(385, 1000), "A1", use_211b=True, use_log=True)[0]),
    ]
    res = {}
    for label, fn in order(tasks):
        res[label] = fn()

    assert res["univ_poly_768x192"] == 1965592 and res["univ_poly_768x192"] < 1966000
    assert res["univ_log_768x192"] == 1889404 and res["univ_log_768x192"] < 1890000
    assert res["p5_5_21_A1_log_384x96"] == 11893 and res["p5_5_21_A1_log_384x96"] < 11900
    assert res["p7_7_43_A1_log_384x96"] == 72232 and res["p7_7_43_A1_log_384x96"] < 72300

    out = {
        "ast_audit": "zero float/complex literals, zero ast.Div, Python 3.14 stdlib only",
        "delta_breach_area": "1/6384",
        "delta_breach_penetration": "-3/76",
        "s309_unconditional_half_area": "4667/39102",
        "s309_unconditional_full_area": "4667/19551",
        "s309_eliminated_full_area": "10217/39102",
        "s309_eliminated_fraction": "10217/19551",
        "post_breach_bounds_1e9": res,
    }
    payload = json.dumps(out, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
    print("source_sha256=" + hashlib.sha256(SOURCE).hexdigest())
    print(payload)
    print("payload_sha256=" + hashlib.sha256(payload.encode("ascii")).hexdigest())
    print("PASS: S308 BREACH QUADRATURE AND S309 POLYTOPE VERIFIED")


if __name__ == "__main__":
    main()
