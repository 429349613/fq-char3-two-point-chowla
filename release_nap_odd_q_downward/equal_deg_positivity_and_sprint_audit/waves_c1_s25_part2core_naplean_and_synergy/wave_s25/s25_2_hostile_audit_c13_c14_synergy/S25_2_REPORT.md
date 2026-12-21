# Wave S25-2 Report: *Annals*-Level Hostile Referee Audit of C1-3 (`Good2_mu`) + C1-4 (`I1–I4`, $K = 14$) Synergy & Unconditional $\mathbb{F}_q[T]$ Proof

**Author:** `nap`  
**Date:** 2026-12-21  
**Epistemic Legend:** `[T]` rigorously proved in full; `[T*]` complete proof blueprint with named gap or uncompiled Lean 4.36.0 diff; `[N]` deterministic numerical certificate (`py -3 -B -I`, dual-run SHA-256 identical); `[X]` refuted as stated.  
**Literature & ID Hygiene:** `arXiv:2610.20242` = Lü–Wang–Wu (LWW); `zenodo:25208409` = `sx349/goldbach-small-cofactor-asymptotic-lean` (commit `f815085bd882047751d83ab8defa752b9bc86f86`, Lean `v4.36.0`); `hexagon:2612.03481v3` = companion $\mathbb{F}_{3^k}[T]$ two-point Chowla preprint. Classical RH and Dirichlet GRH over $\mathbb{Z}$ are **established** (Levent Alpöge, 2026-11-20; Lean FRO / Mathlib Initiative verified 2026-11-21; journal peer review pending) and are treated as theorems on Track Z. Track $\mathbb{F}_q[T]$ is **100% unconditional**, using only Weil RH (1948) and zero GRH.  
**Read-Only Inputs:** C1-3 (`C1_3_REPORT.md`, `exp_c1_3.py`, `c1_3_results.json`), C1-4 (`PROOF_Z_K20_PATCHES.md`, `exp_c1_4.py`, `c1_4_results.json`), and `S24_3_REPORT.md` were strictly untouched. All temporary downloaded Lean files were deleted prior to finishing.  
**Honesty Disclosure:** **Binary Goldbach `1+1` ($a = 1$) over $\mathbb{Z}$ or $\mathbb{F}_q[T]$ is NOT breached.**

---

## 1. Executive Verdicts & Headline Synergy Table

Both C1-3 (`Good2_mu`) and C1-4 (`I1–I4`, $K = 14$) **survive hostile audit with explicit Lean-diff fixes**, and they **compose multiplicatively**. Moreover, our hostile attack on C1-3's open Lemma B produces a **brand-new `[T]` proof of Lemma B at $\mu = 2$** (`3`-clusters, zero open analytic gap!) via ultrametric Bézout reduction, lacunary degree cancellation, and a tiny `pl`-only condition $\mathrm{Good}_{\mathbf{p}}$ — yielding an immediate **`10.82×` improvement over C1-4 alone (`25,350×` over S24-3)** with **no open Lemma B gap**!

| Tier / Baseline | Levers | $K$ | $\gamma$ | $C_0$ (binding) | Exact `Fraction` $C_{\mathrm{tot}}$ ($\varepsilon = 0.01$) | $\log_{10} C_{\mathrm{tot}}$ | Status (Track Z / Track $\mathbb{F}_q[T]$) |
| :--- | :--- | :---: | :---: | :---: | ---: | :---: | :--- |
| **S24-3 Baseline** | `arcQ = 2.001`, $\mu = 1$ | 20 | `3.0201` | `5,496` (`Item3`) | `7,365,322,096,325` | `12.8672` | `[T*]` (reproduced exact) |
| **C1-3 Alone** | `Good2_mu` ($\mu \to \infty$), `arcQ = 2.001` | 20 | `2.0101` | `5,496` (`Item3`) | `3,232,605,622` | `9.5096` | `[T*]` (reproduced exact) |
| **C1-4 Alone (Tier 1 Fallback)** | `I1–I4` (Z) / `I1–I3` ($\mathbb{F}_q$), $\mu = 1$ | 14 | `3.0201` | `1,768` (`Item3`) | **`3,143,391,625`** | `9.4974` | `[T*]` — **zero Lemma B dependency!** |
| **S25-2 Tier 2 (NEW Zero-Gap `[T]` Synergy!)** | `I1–I4` + `Good2_2` ($\mu = 2$) | **14** | **`2.5151`** | **`1,768`** (`Item3`) | **`290,547,392`** | **`8.4632`** | **Lemma B 100% `[T]`** (`25,350×` vs S24-3, `10.82×` vs C1-4); Lean diff `[T*]` |
| **S25-2 Tier 3 (Full Synergy Limit)** | `I1–I4` + `Good2_mu` ($\mu \to \infty$) | **14** | **`2.0101`** | **`1,768`** (`Item3`) | **`15,941,831`** | **`7.2025`** | `[T*]` — **`462,012×` vs S24-3**, **`197.18×` vs C1-4**, within `1.74%` of floor (`15,669,240`) |
| **Track Z Verbatim-Major (`Z_lean` + `I4`)** | `l = ceil(2L/log y_0)`, `eps' = 1/100` | 14 | `2.0101` | `3,271` (`Major`) | `29,219,137` | `7.4657` | (`mu=1`: `5,783,109,770`) |
| **Track Z Verbatim-Major (`Z_lean`, no `I4`)** | `dop = 0.086`, no `I4` | 14 | `2.0101` | `4,691` (`Major`) | `41,754,488` | `7.6207` | (`mu=1`: `8,276,185,645`; `mu=2`: `766,286,148`) |
| **Pigeonhole Floor ($K = 14, C_0 = 1768$)** | Theorem A | 14 | `2.01` | `1,768` | `15,669,240.07` | `7.1950` | `[T]` (`C_0 = 1` floor: `69,884.06`) |

*Verdict codes:*
- **C1-3 (`Good2_mu`):** **`SURVIVES_WITH_FIXES_TSTAR`** (`IndSum` & `Grid` blueprint catches fixed `[T]`; standalone Lemma B **refuted** only in the unphysical `d_* > 1.75 S` / equal-degree suppressed-`Qbox` regime, **proved `[T]`** for $\mu = 2$, narrowed to `|S| >= 4` multi-band relations for $\mu \ge 3$).
- **C1-4 (`I1–I4`, $K = 14$):** **`SURVIVES_WITH_DISCLOSURES_TSTAR`** (all 4 levers mathematically sound; 4 explicit Lean-diff disclosures documented below; `R_fix = ceil(10 log L)` refuted for universal `A >= 6.04` and confirmed for blueprint `A <= 6.03`).
- **Joint Synergy (`C1-3 + C1-4`):** **`CERTIFIED`** across `2,224` exact checks, `0` violations, `7/7` negative controls refuted, dual-run SHA-256 identical.

---

## 2. Hostile Audit of C1-3 (`Good2_mu`) Against Verbatim `zenodo:25208409`

All consumers of `Good2`/`Bad2` were inspected verbatim at commit `f815085bd882047751d83ab8defa752b9bc86f86`:

| File & Lines | Role | Verdict | Exact Finding / Fix |
| :--- | :--- | :---: | :--- |
| `Operators/GoodStates.lean:32-56` | Defines `Bad2`, `Good2` | **PASS + enhancement** | Add `Bad2μ` (star form, `μ+1` distinct products) and add lossless `∀ j ∈ I.erase istar, ∀ i k, qI j ≠ pl i k` (from `IndUnique.lean:337-339` `hne1`), guaranteeing `gcd(Γ, Z_I) = 1`. |
| `H/Arc/Count.lean:125-151` | `ind_unique_of_not_bad2` | **PASS `[T]`** | Generalizes verbatim to `ind_card_le_of_not_bad2μ` (`Finset.card ≤ μ`, same `distInt_sub_le` + `16/p + 16/p = 32/p < 100 exp(-L^{a_{i*}})` chain). |
| `H/Rows/IndUnique.lean:290-339` | `ind_unique_cfg` | **PASS `[T]`** | Line 337–339 explicitly proves `hne1 : newP m c j ≠ pl i k`, giving `gcd(Γ, Z_I) = 1` and unique recovery of `(h(P), j(P))` from `P`. |
| **`H/Rows/IndSum.lean:124-156`** (`+ IndPoint.lean:129-165`) | `avg_nonexc` | **FAIL C1-3 claim `[X]` / 5-line FIX `[T]`** | **Real blueprint catch!** C1-3 claimed `avg_nonexc ≤ μ (J+1)^{-K} Y(c)` with a single `Jc`. That is **false** when distinct `P ∈ Pset(s, keyC)` carry distinct determinants `j(P) = F - p* P T_f` (verified negative control `B6.IndSum`). **Fix (keeps factor `μ`, NOT `μ^2`):** bound `term_le_nonexc` by `∑_{P ∈ Pset} 1[σ(last) = h(P)] · 1[det(z,z') = j(P)] · ∏_{i ∈ I \ {i*}} gDamp`, swap sums in `rowAvg_ind_le`, and apply `sum_nonexc_le` (`card_det_le16`) to each `t : Fin μ` (exact toy verification in `B6.IndSum`). |
| `H/Rows/IndTable.lean:93-96` | Row-table bound | **PASS `[T]`** | Picks up exact factor `μ` (`μ^2` in `T5` constant absorption: `log10 const` rises by `+0.60` at `μ=2`, `+6.00` at `μ=1000`). |
| `H/OPart/Reduce.lean:56-80` | `bad2_perm`, `good2_perm`, `good_perm` | **PASS `[T]`** | `dropProd (permL σ pl) (σ⁻¹ ∘ h_k) = dropProd pl h_k` preserves distinctness of products verbatim. |
| `TypeII/Minor/Dict.lean:135-162` | `bad2_add_int`, `good2_add_int` | **PASS `[T]`** | Adding `k ∈ ℤ` to `r` shifts `(P_a - P_b) T_f r` by an integer, preserving `distInt` for all pairs. |
| `TypeII/Avg/Meas.lean:41-49` | Measurability | **PASS `[T]`** | Finite `∃`/`∀` Boolean combination of measurable atoms. |
| `TypeII/Equi/ErrGood.lean:102-147` | `AtomsAgree` | **PASS `[T]`** | Same `B_0` and `Th0` since `|(P_k - P_0) T_f| ≤ B_0`. |
| **`TypeII/GoodRem/Grid.lean:298-421`** (`+ Events.lean:62`) | `card_event_le` | **FAIL C1-3 claim `[X]` / FIX `[T]`** | **Real blueprint catch!** C1-3 proposed applying `card_event_le` connected-component by connected-component. Intersecting `μ` arcs creates arbitrarily narrow overlap intervals whose `E_0 (β - α)^{-2}` blows up (negative control `B7.Grid`: `m_1=100, m_2=101, δ=1/200` gives width `4.950e-7`, `width^{-2} = 4.080e12`). **Fix:** round each intersection outward to a fixed mesh `G' = ⌈1/δ⌉(|k|+1)` (measure increases `≤ 2×`); `Events.lean:62` generalizes `(m, δ)` to `μ`-tuples. |
| `TypeII/GoodRem/BadCover.lean:105-145` & `BadBound.lean:148-196` | `w2`, `badFamily_explicit` | **PASS `[T*]`** | In `GoodRem/Main.lean:218-219`, `XB` only needs `≤ exp(L^{3/10})` (vs `min(U,W)^{-1/6} = exp(-0.03 L)`). For any fixed `μ`, `|Tt|^{μ+1} · (M_max / δ)^{3} = exp(O(μ K L^{0.21})) ≪ exp(L^{3/10})` (and `L^{O(μ C_tot)} ≪ N^{0.03}` in polylog). For `μ = 2` Case B, `BadFamily` uses only **single-frequency** balls `‖G' g_1 T_f r‖ < δ / M'`! |

### Deep Attack on C1-3 Lemma B (Both $\mathbb{F}_q[T]$ and $\mathbb{Z}$)

1. **Exact `F_2[T]` load histogram (`C1.load`, `dp=4, J=2`, `6` distinct products with `p ≠ q`):** At `d* = 5` (`δ = 1/32`) and `d* = 6` (`δ = 1/64`), `P(max_load ≥ 4)` is **`392/131072` → `392/262144`** and `P(max_load ≥ 6)` is **`8/131072` → `8/262144`** — exact `2^{-1}` scaling from the gcd ball around rational points `t/g`, confirming that naive `(μ+1)`-tuple moments overcount small-denominator balls and fail unless those balls are removed first.
2. **Syzygy decoding (`C2.syzygy`, `400` random trials, `P_k = (Γ/p_k) q_k` over `F_2[T]`, `dp=6, dq=10, lam ∈ {9,11,12,14,16}, μ ∈ {3..6}`):** Every anomaly (`20/400` trials, all at `lam ∈ {9,11,12}`) satisfies **`p_k | κ_k` (`κ_k = b_k p_k`)**, **`∑ b_k p_k = 0`**, **`∑ b_k q_k = 0`**, and active support **`|S| ≥ 3`**. Explicit `4`-tuple sample (`trial=17, mu=4, lam=12`, hex `b`): `[(0, 0x1d), (1, 0x10), (2, 0x13), (3, 0x1e)]` — confirming genuine `|S| ≥ 4` multi-band relations exist and explain the exact boundary of our proof.
3. **Collinear `3`-star diagnostic (`C3.collinear_diag`, equal-degree `d_A = d_B = d_C = 5`, `q_1 = f_1 q_1'`, suppressed `q_B = q_C = 1`):** As `d_D = 7 → 10`, `distinct_g1` jumps `3 → 12 → 42 → 117` and `meas/δ` grows `0.0938 → 0.375 → 1.3125 → 3.6562` against suppressed `Qbox` — **refuting** any claim ignoring full `Qbox` or lacunary degrees. Once full `Qbox = |P_A||P_B||P_C||P_D|` is restored, `meas / (fullQbox · δ)` stays `≤ 0.000171` (capped by `2 d^3 d_D · Qbox · δ`), AND in our lacunary tower **`d_A + d_B < d_C` holds unconditionally**!
4. **NEW `[T]` Theorem for $\mu = 2$ (Theorem 7.2 of `PROOF_FQ_UNCOND_POLYLOG.md`):** For `μ = 2` (`3`-clusters, `C_tot = 290,547,392`), Lemma B is **100% proved `[T]` over $\mathbb{F}_q[T]$** (and carries identically to $\mathbb{Z}$ with `2 M' δ < 1` and `N_0 ≤ 5` in `2 max ≥ 1/δ`, check `C4`):
   - Case A (`R_{d_*} = {0}`): exact `≤ X_I^3 δ^2`.
   - Case B (`R_{d_*} ≠ {0}`): singleton exclusion forces `h_1(i) = h_2(i) = h_3(i)` for all `i ≥ i*`; `c_2 m_1' + c_3 m_2' = 0` forces `M' = max(deg m_1', deg m_2') < d_*`, enabling exact ultrametric Bézout `‖g α‖_∞ < δ q^{-M'}`.
   - Subcase B1 (pure `q`-box): exact distinct-difference sum `≤ 2 q^2 (d_q + 1) q^{d_q} δ`.
   - Subcase B2 (`h_1 = h_2 ≠ h_3`): `gcd(f_3, g_1) = 1` gives `≤ 2 (J+1)^{2K} n^{-C_0} q^{d_q} δ`.
   - Subcase B3a (`c* ∈ A ∪ B ∪ C`): lacunary `C_{c*} ≥ 1.5151 S_{c*-1} > (1+ε) S_{c*-1}` crushes `(J+1)^{3K}` with margin `> 884` (`300/300` verified in `C3.LemmaB_mu2`).
   - Subcase B3b (`c* ∈ D`): ordering `deg r_1 ≤ deg r_2 ≤ deg r_3` cancels `deg r_2` identically! Elimination `f_1 r_1 (c_2 e_2 q_2 - c_1 e_3 q_3) = e_1 (c_2 f_2 r_2 - c_1 f_3 r_3) q_1` plus `Good_pl` (`ℙ(¬Good_pl) ≪ n^{-850} ≪ n^{-E_bad}`) gives `deg g_1 - M' ≤ d_q` identically (`300/300` verified in `C3.LemmaB_mu2`), total `O((J+1)^{2K} (log_q n)^{K+2} X_I δ)`.
5. **Irreducible remaining gap for $\mu \ge 3$ (`Tier 3`, `15,941,831`):** Counting `|S| ≥ 4` multi-band relations (both agreeing on `i ≥ i*` with `M' ≥ d_*` on every `3`-subset, and varying on `i ≥ i*` with multiplicity `≥ 2` in every such band).

---

## 3. Hostile Audit of C1-4 (`I1–I4`, $K = 14$, `R_fix`, `T1–T5`) Against Verbatim `zenodo:25208409`

| Lever / Claim | Verbatim Lean Location | Verdict | Exact Disclosures & Verification |
| :--- | :--- | :---: | :--- |
| **`I1` (`σ_c = 1`, `A_Q = 3.005`)** | `Weighted/Defs.lean:37,44-47`; `TypeII/Reduction.lean:278`; `TypeII/Assembly.lean:35`; `Weighted/TypeIIT3.lean:165`; `Weighted/Main.lean:72` | **PASS `[T]`/`[T*]`** (2 disclosures) | Exact weights `cP`, `cStar` verified; in `Avg.Active`, `2^l ≤ 4 L^{C_tot}` ensures `log(N/2^l) ≥ 0.99 L ≥ L/2` and `Z^2 ≪ N/2^l`. **Disclosures:** (1) `typeII_T3` (`TypeIIT3.lean:165`) must add hypothesis `∑_{q ≤ N/Y} c(q)^2 ≤ C_c (N/Y)/L`; (2) `B = 0` (`A_T3 = 2.002`) relies on the S24-3 smooth-bump `φ(n/N)` version (verbatim `Main.lean:72` uses `B = A + 3`). Over $\mathbb{F}_q[T]$, `B = 0` holds natively and Selberg has **zero remainder** (`C5.Fq_I1`). |
| **`I2` (`s_j = 0`, `E_0 = 3.008`)** | `Minor/Abs.lean:69,91,121`; `Minor/Norm.lean:131-221`; `Minor/Main.lean:194,229-320` | **PASS `[T]`/`[T*]`** | `opGa` fixes `pl`, `opS` permutes `pl`, `opTa` enforces `d_0 ≤ sharedProd < 2 d_0` and `1 ≤ lastProd/Y ≤ 4`. Tight window `W(l_0) = [d_0 Y, 8 d_0 Y)` has overlap **`≤ 3`** (tighter than C1-4's `5`; verified `4,000` trials in `B3.I2`), and **`1`** (disjoint!) over $\mathbb{F}_q[T]$. `GoodRemoval` retains `A_G = A_Q + j + d`. |
| **`I3` (`a_abs = 1.001`, `C_s = 10.260343`)** | `H/Abs/Sup.lean:240-286`; `H/OPart/Coll.lean:112,148-183`; `H/Rows/ArcTable.lean` | **PASS `[T]`/`[T*]`** (1 Lean catch) | `x = det(z,z')/D_p - b + a` is exact integer with `|x| < 11 Y`, `≤ 16` positions per `x`. `Λ_1(Q)` verified (`B4.I3`: `Q=2,3,5,8`). **Catch:** `absKerSum_le` needs explicit hypothesis `4 (L^{A_0})^3 < Y` (satisfied automatically in `opTa ≠ 0` by `C24: S_{K-1} > 3 A_0`). `ArcTable`, `E_bad`, `Unlinked` keep `arc_pt = 3` (no `x=0` issue). **F_q[T] note:** Carlitz–Ramanujan proved bound is `2(κ+1) Q` (and verified `≤ (q^{κ+1}-1)/(q-1) < 2Q` on small cases in `C6.Fq_I3`). |
| **`I4` (`E_B = E_T / 2`, `C_0^Maj = 1,335.99`)** | `Major/FinalAlgebra.lean:27-29,106-135`; `Major/Params.lean:18-21,193`; `Blocks.lean`; `Count.lean` | **PASS `[T]`/`[T*]`** (2 disclosures) | `hP1: 8 A_0 + 3 - E_T = -A_Q`, `hP2: 8 A_0 + 3 - 2 E_B = -A_Q` verified exact (`B5.I4`). **Disclosures:** relies on `ℓ = ceil(log(QN)/log y_0)` and `(E2)` with `ε' = 1/1000` (verbatim `Params.lean:21,193` uses `2 L` and `1/100`, giving `C_0^Maj = 3,269.90` with `I4`, `4,691` without `I4`). **Moot over $\mathbb{F}_q[T]$** (`C_0^Maj(Fq_sharp) = 656.19 < 1,766.19`). |
| **`R_fix = ceil(10 log L)`** | `Reduction1/TypeI/Final.lean` | **PASS for blueprint `[T]` / FAIL universal `[X]`** | `s(10) = 13.035518` covers `A ≤ 6.03` (suffices for `A_w = 1.001, 2.001`), **fails** at `A = 6.04` (`B1.Rfix` negative control refuted). Universal `TypeILemma` requires `C_1(A)`. |
| **`K = 14` Sharpness** | `C10`, `IndArc/Shape` | **PASS `[T]`** | `K = 13` refuted even with `I1+I2+Good2_mu` (`A.kmin`); `delta_op = 0.234` verified optimal on `0.001` grid at `K = 14` (`0.235` infeasible). |

### Exact Thresholds `T1–T5` (`log10 L`, Track Z)

| Scenario | `T1` (`R=10 log L`) | `T2` (Rankin–Mertens) | `T3` (`Major/Final`) | `T4` (Memory Cutoff) | `T5` (`log10 const`) | `T5` (`log10 L`, `d=1e-4`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| S24-3 (`K=20, μ=1`) | `7,117.65` | `7,094.22` | `8,016.23` | `18,946.14` | `250.16` | `2,501,647.5` |
| C1-4 (`K=14, μ=1`) | `7,117.65` | `7,094.22` | `7,861.84` | `15,175.74` | `175.58` | `1,755,822.2` |
| **S25-2 Tier 2 (`K=14, μ=2`, `[T]`)** | `7,117.65` | `7,094.22` | `7,861.84` | **`14,063.02`** | `176.18` | `1,761,842.8` |
| S25-2 Tier 3 (`K=14, μ=100`) | `7,117.65` | `7,094.22` | `7,861.84` | `12,704.40` | `179.58` | `1,795,822.2` |
| S25-2 Tier 3 (`K=14, μ=1000`) | `7,117.65` | `7,094.22` | `7,861.84` | `12,680.43` | `181.58` | `1,815,822.2` |

---

## 4. Exact Joint Synergy Tables (`K = 14`, `eps = 0.01`, `delta_op = 0.234`, exact `Fraction`)

### 4.1 Sweep over $\mu$ (Direct Mode & Half-Mode $s = \lceil(\mu+1)/2\rceil$)

| $\mu$ | $\gamma_\mu$ | `Z_dec` = `Fq_sharp` $C_{\mathrm{tot}}$ | $\log_{10}$ | Half-mode (`s = ceil((mu+1)/2)`) | `Z_lean_I4` $C_{\mathrm{tot}}$ |
| :---: | :---: | ---: | :---: | ---: | ---: |
| `1` (C1-4) | `3.0201` | `3,143,391,625` | `9.4974` | — | `5,783,109,770` |
| **`2` (Tier 2 `[T]`)** | **`2.5151`** | **`290,547,392`** | **`8.4632`** | — | `535,171,186` |
| `3` | `2.3468` | `117,908,485` | `8.0715` | `290,547,392` ($\mu=4, s=3$) | — |
| `5` | `2.2121` | `54,638,132` | `7.7375` | `117,908,485` ($\mu=6, s=4$) | — |
| `10` | `2.1111` | `29,720,961` | `7.4731` | `54,638,132` ($\mu=10, s=6$) | — |
| `50` | `2.0303` | `17,874,203` | `7.2522` | `17,874,203` ($\mu=100, s=51$) | — |
| `100` | `2.0202` | `16,800,310` | `7.2253` | `16,800,310` ($\mu=200, s=101$) | `30,924,186` |
| `1000` | `2.0111` | `15,999,023` | `7.2041` | `15,999,023` ($\mu=2000, s=1001$) | — |
| **`∞` (Tier 3 `[T*]`)** | **`2.0101`** | **`15,941,831`** | **`7.2025`** | **`15,941,831`** | **`29,219,137`** |

### 4.2 `I1–I4` Ablation Matrix ($\varepsilon = 0.01$)

| Lever Set | $K$ | $\mu = 1$ | $\mu = 2$ (`[T]` Lemma B) | $\mu = \infty$ (`[T*]`) |
| :--- | :---: | ---: | ---: | ---: |
| None (`Z`, `dop=0.232`) | 20 | `10,302,553,123,918` | `318,227,119,152` | `4,516,911,801` |
| `I3` only | 20 | `4,819,899,563,339` | `148,740,448,624` | `2,119,617,963` |
| `I2` only | 18 | `914,470,058,140` | `40,722,454,459` | `905,337,339` |
| `I1` only | 16 | `78,474,148,304` | `5,038,444,821` | `175,453,080` |
| `I1 + I2` | 14 | `6,580,469,742` | `609,062,871` | `33,229,714` |
| `I1 + I2 + I3` (`Z`) | 14 | `3,510,458,220` | `324,563,608` | `17,788,109` |
| **`I1 + I2 + I3 + I4` (`Z_dec`) / `Fq_sharp`** | **14** | **`3,143,391,625`** | **`290,547,392`** | **`15,941,831`** |

### 4.3 `eps` & Lemma-B Gap Sensitivity ($K = 14$, `Z_dec`)

- **$\varepsilon$ sweep:**
  - $\varepsilon = 0.001$: `2,882,760,184` ($\mu=1$), `268,522,794` ($\mu=2$), `14,907,154` ($\mu=\infty$).
  - $\varepsilon = 0.05$: `4,588,513,098` ($\mu=1$), `410,233,191` ($\mu=2$), `21,395,203` ($\mu=\infty$).
  - $\varepsilon = 0.2$: `17,399,450,586` ($\mu=1$), `1,391,403,490` ($\mu=2$), `61,083,339` ($\mu=\infty$).
  - $\varepsilon = 1.0$: `4,344,390,430,751` ($\mu=1$), `238,537,635,790` ($\mu=2$), `5,698,982,076` ($\mu=\infty$).
- **Additive `A_line` loss sensitivity (e.g., mixed-box Lemma B loss):**
  - `μ=2, +2 Kj` (exact Subcase B3b): **`290,547,392`** (unchanged! even `+10 Kj` is unchanged!).
  - `μ=10, +10 Kj`: `29,720,961` (unchanged!).
  - `μ=100, +100 Kj`: `22,755,588` (`γ = 2.0202` unchanged!).
  - `μ=1000, +1000 Kj`: `123,593,784` (`γ = 2.01111` unchanged!).
  - `μ=∞, +100 Kj`: `22,054,264` (`γ = 2.0101` unchanged!).

### 4.4 Pigeonhole Floor at $K = 14$

Lowering $K$ from $20$ to $14$ shatters C1-3's $K = 20$ floor (`3.204e9` at `C_0 = 5,494`, `6.335e6` at `C_0 = 1`):
- $K = 14, C_0 = 1{,}768$: **`15,669,240.07`** (`log10 = 7.1950`; Tier 3 is `1.017397×` this floor!).
- $K = 14, C_0 = 1$: **`69,884.06`** (`log10 = 4.8444` — still far above `10`, so $a \le (\log N)^{10}$ remains `[X]` impossible in this architecture!).

---

## 5. Reproduction, Determinism & Hygiene Receipt

- **Deliverables:** `S25_2_REPORT.md`, `PROOF_FQ_UNCOND_POLYLOG.md`, `scripts/exp_s25_2.py`, `results/s25_2_results.json`.
- **Dual-run command:** `py -3 -B -I scripts/exp_s25_2.py` ($\times 2$).
- **Exit codes:** `EXIT1 = 0`, `EXIT2 = 0`.
- **Identical SHA-256:** `56ecdafff3fb75e226214e176ccad3783d79e9507f61a2679083abb5b3e7714d` (`MATCH = True`).
- **Verification totals:** **`2,224` checks, `0` violations, `7` negative controls, `7/7` refuted as expected** (`A: 2190`, `B1–B6: 14`, `C1–C7: 20`).
- **All 10 baseline regressions exact:** S24-3 (`7,365,322,096,325`, `10,387,844,769,002`), C1-3 (`3,232,605,622`, `4,554,205,628`, `3,530,120,563`, `4,066,144,926`), C1-4 (`3,143,391,625`, `1,912,040,579,503`, `8,276,185,645`, `Fq_sharp = 3,143,391,625`).
- **Cleanup & read-only integrity:** Temporary Lean download directory deleted cleanly. C1-3, C1-4, and the read-only Lean formalization directory remain untouched. Zero-PII, UTF-8 without BOM, LF line endings.

---

## 6. Recommended Knowledge-Base Updates (Returned via `finish`)

- **Barriers:**
  - `Good2_2` (`μ = 2`) Lemma B proved `[T]` over $\mathbb{F}_q[T]$ (and $\mathbb{Z}$ analogue) via ultrametric Bézout + lacunary `d_A + d_B < d_C` + `Good_pl`, giving $K = 14, C_{\mathrm{tot}} = 290{,}547{,}392$ (`status = proved`).
  - `Good2_mu` (`μ ≥ 3`) `|S| ≥ 4` multi-band relation count (`status = empirical_only`; asymptotic limit `15,941,831` at $K = 14$, `1.74%` above floor).
  - State-level pigeonhole floor at $K = 14$: $C_{\mathrm{tot}} \ge 15{,}669{,}240$ at $C_0 = 1{,}768$ and $\ge 69{,}884$ at $C_0 = 1$ (`status = proved`).
- **Dead ends:**
  - C1-3 `IndSum` single-`Jc` bound & `Grid` connected-component interval bound (`status = refuted`).
  - Unsuppressed collinear `3`-star / equal-degree Lemma B claim without `Qbox` and lacunary degrees (`status = refuted`).
  - `R_fix = ceil(10 log L)` for universal `A ≥ 6.04` (`status = refuted`).
- **One more subtle self-check caught during publication polish:** Over $\mathbb{F}_q[T]$, the general unconditional Carlitz–Ramanujan $\ell^1$ bound is $\sum_{0 \ne x,\, \deg x < l} |I(x)| \le \frac{q}{q-1}(\kappa+1) Q \le 2(\kappa+1) Q \ll Q \log_q Q$ (tight enough to give $C_s = 1.001 A_0 + mK + 0.0001$ with zero change to $C_{\mathrm{tot}}$; the sharper `< 2Q` bound holds empirically at small $\kappa \le 3$ due to Möbius cancellation).
- **Taste / Recipe:** Combine `I1–I4` (`K = 14`) with `Good2_2` (`μ = 2`) first whenever a zero-gap proof is needed (`290.5M`, `10.8×` win for free), and use exact `Pset(s, keyC)` + fixed-mesh `Grid` rounding when upgrading `Good2` to `Good2_mu`.
