import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "wave_s23" / "s23_3_positivity_boost_and_chenpos_v2" / "scripts"))
import exp_s23_3_positivity_boost as s23

cases = [
    ("3", 3, Fraction(492, 1000), Fraction(343, 10000), Fraction(1944, 10000), Fraction(16, 10), Fraction(112, 100)),
    ("5", 5, Fraction(482, 1000), Fraction(343, 10000), Fraction(1944, 10000), Fraction(16, 10), Fraction(112, 100)),
    ("7", 7, Fraction(476, 1000), Fraction(343, 10000), Fraction(1944, 10000), Fraction(16, 10), Fraction(112, 100)),
    ("all_odd", None, Fraction(460, 1000), Fraction(336, 10000), Fraction(1905, 10000), Fraction(17, 10), Fraction(115, 100)),
]

for name, pch, c, r, l0, al, be in cases:
    _, _, d4 = s23.d4_exact_frac(Fraction(2495, 10000), c)
    rp = dict(
        c_f=c, h0=Fraction(496, 1000), B=Fraction(3738, 10000), C=Fraction(4065, 10000),
        A=Fraction(43, 100), r=r, l0=l0, rp=Fraction(7, 1000), d=Fraction(1398, 10000),
        alpha=al, beta=be,
    )
    hm10 = s23.app_strip_exact_frac(**rp, n_sub=10, allow_relaxed_u1=True)
    hm20 = s23.app_strip_exact_frac(**rp, n_sub=20, allow_relaxed_u1=True)
    hm40 = s23.app_strip_exact_frac(**rp, n_sub=40, allow_relaxed_u1=True)
    mm500, ret500, del500 = s23.mm_exact_int(pch, 500, c, Fraction(496, 1000), use_L6674=True)
    mm1000, ret1000, del1000 = s23.mm_exact_int(pch, 1000, c, Fraction(496, 1000), use_L6674=True)
    lb_1k_10 = float(1 - 2 * (mm1000 + hm10["strip"] + d4))
    lb_1k_20 = float(1 - 2 * (mm1000 + hm20["strip"] + d4))
    lb_1k_40 = float(1 - 2 * (mm1000 + hm40["strip"] + d4))
    lb_500_20 = float(1 - 2 * (mm500 + hm20["strip"] + d4))
    print(
        f"{name:7s} | M500 ret={ret500:4d} MM={float(mm500):.6f} | "
        f"M1000 ret={ret1000:4d} del={del1000:5d} MM={float(mm1000):.6f} | "
        f"HM10={float(hm10['strip']):.6f} HM20={float(hm20['strip']):.6f} HM40={float(hm40['strip']):.6f} | "
        f"LB(1k,10)={lb_1k_10:.6f} LB(1k,20)={lb_1k_20:.6f} LB(1k,40)={lb_1k_40:.6f} LB(500,20)={lb_500_20:.6f} | "
        f"D={float(hm40['D_val']):.7f} H1={float(hm40['H1']):.7f} I_sum20={float(hm20['I_sum']):.4f} I_sum40={float(hm40['I_sum']):.4f}"
    )
