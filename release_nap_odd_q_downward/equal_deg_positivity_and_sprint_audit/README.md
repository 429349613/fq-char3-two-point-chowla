# Equal-Degree `22/125 > 1/6` Positivity Transfer, `AS-Gauss` Lean 4.36.0 Library, and Hostile-Refereed Odd-$q$ Theorems

- **Author / Contributor:** **`nap`** (`@CappuChira`, `nap <249539153+CappuChira@users.noreply.github.com>`)
- **Date:** `2026-12-21` (UTC+8)
- **Repository Placement:** `release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/` (strictly disjoint from collaborator `@429349613`'s files outside `release_nap_odd_q_downward/`)

---

## Contents & Honest Epistemic Calibration

| Subdirectory | Scope | Status & Evidence |
|---|---|---|
| [`equal_deg_positivity/`](equal_deg_positivity/S16_1_REPORT.md) | Audit of `hexagon:2612.01695v1` Part II (§§15–19, App. A) and transfer of the `>= 22/125 = 0.176 > 1/6` positivity bound to **equal-degree twin primes** ($Q = P + h$, $0 \neq h \in V_n$) and **equal-degree Goldbach** ($P + \lambda Q = h$, $\lambda \in \mathbb{F}_q^\times \setminus \{-1\}$, $h \in (1+\lambda)T^n + V_n$) over **every fixed odd prime power $q = p^r \ge 3$** (covering $q = 5, 7$, all 134 open odd fields $< 719$, $625 = 5^4$, and char $3$). | **`[T*]`** (`CONFIRMED_EQUAL_DEG_POSITIVITY`, `1,266/1,266` fresh from-scratch Python checks, `0` violations). **Important caveats:** base preprint `hexagon:2612.01695v1` is an unreviewed, primarily AI-generated `v1` draft (*"Human understanding: no parts"*, no Lean); applies `S8-2` `[BUG-GAP-1]`/`[BUG-GAP-2]`/`[NOTE-5]`, `S15-1` `[EQ-PATCH-1..4]`, and red-team fixes **`[EQ-PATCH-2a/2b]`** & **`[NOTE-8-REFINE]`**. Yields **qualitative positive lower density $\ge 22/125$** (unrounded `0.20112836`) at fixed $q$ with ineffective $n_0(q)$ — **NOT** full asymptotic $1 + o(1)$ (which still requires cancelling $T_5^{\mathrm{surv}}$). Standalone source-only Lean `v4.36.0` `ChenPos` positivity-core certificate (`equal_deg_positivity/lean_chen_pos/`, `29` files, `3,138` lines, max `159` L/file, **`127/127`** theorems strictly in `{propext, Classical.choice, Quot.sound}`, `0` `sorry`/`axiom`/`native_decide`) is bundled alongside [`S16_2_REPORT.md`](equal_deg_positivity/S16_2_REPORT.md) (certifying §19 pattern identities, real `log`/`exp`/Selberg enclosures, all `317`/`257` §19.3 rectangles, App. A `w(t)` FTC & `I_0^*..I_3^*`, `22/125 > 1/6`, and `[EQ-PATCH-1, 3]` — **not** the analytic Part II proofs). |
| [`asgauss_and_refereed_theorems/`](asgauss_and_refereed_theorems/README.md) | (1) Standalone source-only **Lean `v4.36.0` + Mathlib (`fc4f59e5`)** `ASGauss` library (`25` files, max `159` L/file, `0` errors/warnings, `0` `sorry`/custom `axiom`/`native_decide`, **`135/135`** public declarations strictly in `{propext, Classical.choice, Quot.sound}`), incl. the corrected twisted Frobenius law $f_{x^p, \psi_c} = f_{x, \psi_{c^{q/p}}}$ (`Erratum #1`); (2) **17-page Tectonic PDF** ([`paper/main.pdf`](asgauss_and_refereed_theorems/paper/main.pdf)) of the 4 hostile-refereed repaired theorems (`KUZ-Th(Q_0)` incl. `Lemma A3` fix & necessary $q$-dependence; 3-part `Branch-I` rigidity; `S_Mob` with sharpened $q^{-\ell - 2d_*}$ factor & $H \ne 0$; and **downgraded & repaired `S5.2-1`** fixing `1/\varphi(C) -> 1/|M|` and `1/16 -> 1/40` polygon margin); (3) Wave S14 reports (`S14_1..4`) and Waves S1–S14 obstruction atlas. | **`[T]`/`[T*]`/`[N]`/`[X]`** — `4/4` standalone Python scripts exit `0`; PDF `0` warnings / `0` undefined refs; `ASGauss` `135/135` standard axioms. |
| [`dec2026_frontier_transfer/`](dec2026_frontier_transfer/S15_2_REPORT.md) | Gate-0 primary-source audit and transfer test of four Dec 17–20, 2026 mechanisms: `arXiv:2612.04734` v2 (Bag–Baier–Chakraborty–Lynch), `hexagon:2612.04483v1` (Everglaise), `hexagon:2612.04812v1` (Pouly) + `arXiv:2612.29402` v1 (Richter–Teräväinen), and `hexagon:2612.04011v1` Appendix D (Wroński, GRH-free bilateral Kloosterman bound — survived hostile audit with no fatal gap found). | **`ALIVE_TOOL`** (`0/4` break the $q = 5, 7$ or $\mathbb{Z}$ `1+1` ceiling; all 4 yield verified tools/diagnostics; script exit `0`). |
| [`waves_s19_s20_small_odd_q/`](waves_s19_s20_small_odd_q/README.md) | **Wave S19** (`GL_n` Coxeter–Bruhat Iwahori–Hecke `2n - 3` spectral collapse, exact near-Steinberg circularity theorem, and char-5 $\mathcal{B}_s(U,V)$ audit) + **Wave S20** (unconditional elementary iterated $q$-VdC power-saving $k$-point Chowla on smooth-derivative $\mathcal{S}_{p,\varepsilon}(n)$ for every fixed odd prime $p \ge 3$ incl. $q = 5, 7$, plus `T2`–`T6` structural obstructions and honest open-front boundary note). | **`[T]`/`[N]`/`[X]`** — `5/5` suites, `0` violations (`verify_s20_alien_mechanisms.py`); `T2`–`T6` retire specific fixed-derivative/static-weight routes while keeping $q = 5, 7$ full `1 + o(1)` open (`Q`-averaged $\mathcal{I}_{n-1}$ sums, non-static critical-polynomial lifts). |
| [`waves_s21_s24_chenpos_v2_and_kloosterman/`](waves_s21_s24_chenpos_v2_and_kloosterman/README.md) | **Waves S21–S24**: (1) **`ChenPosV2` Lean `v4.36.0` (`213/213` theorems)** certifying equal-degree odd-$q$ positivity cores **`p=3 >= 9201/10000` (`5.23x`)**, **`p=5 >= 8284/10000` (`4.71x`)**, **`p=7 >= 7906/10000` (`4.49x`)**, **`all odd >= 7023/10000` (`3.99x`)** + **`L3810Lemma.lean`** (`0` `sorry`/`native_decide`/custom axioms, Part II budgets explicit in `master_v2_of_budgets`); (2) **Kloosterman-square `Adm_{B^2}` duality `K_b(M_1, M_2)`** (`err <= 2.98e-15`, Frobenius-split `N_hit <= 7 q^{(1-1/p)b}`, squarefree `op/MP = 0.456–0.774`); (3) **3-line $U_L^p$ quotient theorem** eliminating 100% of $q^{2a}$ on $G_{B^2}$; (4) hostile-audited **`K=20` polylog cofactor-Goldbach/twin-primes blueprint** (`C_tot = 7,365,322,096,325` / `10,387,844,769,002`, unconditional via Weil RH 1948 on $\mathbb{F}_q[T]$, and under established Dirichlet GRH on $\mathbb{Z}$). | **`[T]`/`[T*]`/`[N]`/`[X]`** — `ChenPosV2` `lake build --wfail` exit `0` (`0` err/`0` warn, `106` files); `S21`–`S24` Python verifiers `0` violations. |
| [`waves_c1_s25_part2core_naplean_and_synergy/`](waves_c1_s25_part2core_naplean_and_synergy/README.md) | **Waves C1 & S25 (Final Sprint Pack)**: (1) **`Part2Core` Lean `v4.36.0` (`158/158` decls)** — `lem:odd-rec`, `lem:row-car-dual`, `L3810`, `L6674`, Wronskian; (2) **`NapNewTheorems` Lean `v4.36.0` (`157/157` decls)** — S24 Frobenius-splitting collision bound, concrete S22 `U_L` quotient bound, S20 `q`-VdC algebraic core; (3) **`C1-3 + C1-4` hostile-audited synergy (`S25-2`)** — **`K = 14`** + **`Good2_μ`**, NEW zero-gap `[T]` Lemma B at `μ=2` giving **`C_tot = 290,547,392`** (`25,350×` vs S24-3), `μ → ∞` `[T*]` **`15,941,831`** (`462,012×` vs S24-3), plus complete unconditional Weil-RH `PROOF_FQ_UNCOND_POLYLOG.md` (`a=1` NOT breached); (4) **`S25-1` & `C1-5` tools/obstructions** — exact CRT `P_B`, `Ω(q^{2b/p}/b)` disproof of uniform `|K_b| ≪ q^{-b}`, `K_b^{rat}` / `L_b`, `Gap K2` obstruction, H-avg `M_2` retirement. | **`[T]`/`[T*]`/`[N]`/`[X]`** — `315/315` pure standard axioms (`528/528` w/ `ChenPosV2`), `0` warnings; `174,565` + `2,224` + `132` + `850` Python checks, `0` violations. |

---

## Key Corrections Caught by Hostile Audits

1. **`S16-1` `[EQ-PATCH-2a/2b]`** (in `equal_deg_positivity/S16_1_REPORT.md`): Caught a 1-dimension shortfall in `S15-1`'s twin-prime Subcases `T1`/`T2` (`h' = p deg d` hits only `243/729 = 1/3` in `F_3` toy check; fixing **`h' = p deg d + 1`** restores `243/243` exact multiplicity `1`), plus clarified `T2` cancellation criterion (`deg F ≡ s mod p`, fallback `u_{n-2}` gives `d ≡ -3 ≢ -1 mod p`).
2. **`S14-3` `S5.2-1` downgrade & repair** (in `asgauss_and_refereed_theorems/reports/S14_3_REPORT.md` & `paper/main.pdf`): Refuted the earlier `q^{1-x}/\varphi(C)` main term (`(x, c) = (2/5, 3/4)` gap `+1/20`), repaired to `q^{y_0}/|M|`; fixed polygon margin from `1/16` to **`1/40 = 0.0250`**; fixed reciprocity sign `Q_1 - Q_2 -> Q_2 - Q_1`.
3. **`S14-3` `KUZ-Th(Q_0)` / `Branch-I` / `S_Mob`**: Fixed `Lemma A3(1),(4)` shift bug (`Kl_{sc}(m bar(r) h, n)` vs `Kl_{sc}(m bar(r), h n)`), disclosed necessary `q`-dependence (`sum_{c in M_1} Kl_{Tc} = q^2 - 1`), restored 5 omitted hypotheses in `Branch-I` rigidity (incl. Teichmüller lifts on `F_9, deg Q = 2`), added `H != 0` & tightened `q^{-l - 2 d_*}` in `S_Mob`.
4. **`S14-2` `AS-Gauss` Erratum #1**: Over non-prime $\mathbb{F}_{p^r}$ ($r \ge 2$), $f_{x^p} = f_x$ holds iff $\psi_0$ is $\operatorname{Frob}_p$-invariant (general law $f_{x^p, \psi_c} = f_{x, \psi_{c^{q/p}}}$ proved in Lean).

---

## 2026 Academic Calibration & Identifier Discipline

- Classical RH and Dirichlet GRH over $\mathbb{Z}$ are proved (Levent Alpöge, Nov 2026; Lean FRO / Mathlib Initiative verified under standard axioms; journal peer review pending). None of the results here relies on $\mathbb{Z}$-RH/GRH.
- `arXiv:` and `hexagon:` identifiers are strictly separated throughout.

---

## Quick Reproduction

```sh
# Equal-degree positivity audit & red-team (pure Python 3 stdlib)
(cd equal_deg_positivity && python -B -I scripts/exp_s15_1_chen_equal_deg.py)
(cd equal_deg_positivity && python -B -I scripts/redteam_s16_1_equal_deg.py)

# Dec 2026 frontier transfer audit
(cd dec2026_frontier_transfer && python -B -I scripts/exp_s15_2_dec2026_sparks.py)

# Waves S19-S20 smooth-derivative q-VdC & structural obstruction atlas (5/5 suites, 0 violations)
(cd waves_s19_s20_small_odd_q && python -B -I wave_s20_alien_mechanisms/scripts/verify_s20_alien_mechanisms.py)

# Waves S21-S24 ChenPosV2 Lean 4.36.0 (213/213 std axioms) & Kloosterman-square verifier
(cd waves_s21_s24_chenpos_v2_and_kloosterman/wave_s24/s24_2_chenpos_v2_lean_build/lean_chen_pos_v2 && lake build --wfail)
(cd waves_s21_s24_chenpos_v2_and_kloosterman/wave_s24/s24_1_zp_shift_target_ab && python -B -I scripts/exp_s24_1_target_ab.py)

# Waves C1 & S25 Part2Core (158/158) + NapNewTheorems (157/157) + synergy audit
(cd waves_c1_s25_part2core_naplean_and_synergy/wave_s25/s25_3_verify_clean_pack_c1_2_c1_6_lean && python -B -I scripts/verify_c1_2_c1_6_lean.py)
(cd waves_c1_s25_part2core_naplean_and_synergy/wave_s25/s25_2_hostile_audit_c13_c14_synergy && python -B -I scripts/exp_s25_2.py)

# Standalone AS-Gauss Lean 4.36.0 build (needs Lean v4.36.0 + Mathlib rev fc4f59e5)
(cd asgauss_and_refereed_theorems/lean && lake build)
```
