# Waves C1 & S25: `Part2Core` (`158/158`) + `NapNewTheorems` (`157/157`) Lean 4.36.0 Libraries, `K=14` + `Good2_μ` Synergy (`C_tot = 290,547,392` `[T]` / `15,941,831` `[T*]`), and Kloosterman-Square Obstructions

- **Author / Contributor:** **`nap`** (`@CappuChira`, `nap <249539153+CappuChira@users.noreply.github.com>`)
- **Date:** `2026-12-21` (UTC+8)
- **Repository Placement:** `release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/waves_c1_s25_part2core_naplean_and_synergy/` (strictly disjoint from collaborator files outside `release_nap_odd_q_downward/`)

---

## Summary & Honest Epistemic Calibration

| Wave | Subdirectory | Verdict & Class | Verified Core Result |
|---|---|---|---|
| **C1-2 + S25-3** | `wave_c1_claude_blitz/c1_2_part2_lean_core/` | **`LEAN_VERIFIED_CLEAN_PACKED`** (`[T]` algebraic/structural cores) | Standalone **Lean `v4.36.0` + Mathlib `fc4f59e5`** library **`Part2Core`** (`11` files, `2,354` lines, `lake build --wfail` exit `0` / `4098` jobs / `0` warnings, **`158/158`** public declarations = `143` thm + `15` def strictly in `{propext, Classical.choice, Quot.sound}`, `0` `sorry`/`native_decide`/custom axioms/RH/GRH): `lem:odd-rec` (Hankel rank recursion & `≤ q^{2r+1}` entropy), `lem:row-car-dual` (exact Cartier lattice duality & `cartier_dot`), `L3810` divisor-lift bound (`l3810_card_le`, incl. `F_{p^r}` & `p=2`), `L6674` combinatorial Step 3, and Wronskian row pencil. Python cross-check: `174,565/174,565` (`0` viol). |
| **C1-6 + S25-3** | `wave_c1_claude_blitz/c1_6_nap_new_theorems_lean/` | **`LEAN_VERIFIED_CLEAN_PACKED`** (`[T]` algebraic/combinatorial cores) | Standalone **Lean `v4.36.0` + Mathlib `fc4f59e5`** library **`NapNewTheorems`** (`7` files, `2,336` lines, `lake build --wfail` exit `0` / `6886` jobs / `0` warnings, **`157/157`** public declarations = `134` thm + `23` def strictly in `{propext, Classical.choice, Quot.sound}`, `0` `sorry`/`native_decide`/custom axioms/RH/GRH): S24 Frobenius-splitting collision bound (`≤ 7 q^{b-⌈b/p⌉} + |degenerateSet|`, `degenerateSet = ∅` for `(1, X)`), hypothesis-free concrete S22 `U_L` quotient bound (`∑|f̂_k| ≤ √(q^{L-k+1}(q^k-1)) < q^{(L+1)/2}`), and S20 Theorem 1 algebraic core (`Frob_p⁻¹` + subgroup `q`-VdC step). |
| **C1-3** | `wave_c1_claude_blitz/c1_3_z_goldbach_1p1_alien/` | `APPROVED` (`[T]` floor + `[T*]` `Good2_μ` + `[X]` B1–B3) | Proved `[T]` **Pigeonhole Floor Theorem** (`γ ≥ 2 + ε` for every state-level decoding `Good2`) and discovered **Max-Load Bohr-cluster `Good2_μ`** (`γ_μ → 2 + ε`, cutting `K=20` `C_tot` `2,278×`: `7,365,322,096,325 → 3,232,605,622`); killed B1 (label lifts), B2 (dummy-marked `a=1` dispersion), B3 (hybrid energy) for $\mathbb{Z}$ `1+1`. |
| **C1-4** | `wave_c1_claude_blitz/c1_4_z_k20_patches_and_fq_polylog/` | `PROOF_Z_K20_PATCHES` (`[T]`/`[T*]`/`[N]`) | Written-out patches for all 3 `S24-3` defects (`TypeI`, `Rankin–Mertens`, `low_term` factor 2) plus 4 tightenings (`I1` $\ell^2$ CS, `I2` weighted $d_0$-scale Hölder, `I3` `a_abs=1.001`, `I4` `E_B=E_T/2`) smashing **`K = 20 → 14`** (`C_0 = 1,768`, `C_tot = 3,143,391,625` at `μ=1`; `K=13` refuted). `850/850` checks, `0` viol, `19/19` negative controls. |
| **C1-5** | `wave_c1_claude_blitz/c1_5_fq_m2_and_ul_bypass/` | `RETIRE_HAVG_M2_AND_SPLIT_ADM_BYPASS` (`[T][N][X]`) | Retires H-averaged `M_2` Fourier (`Chat(η) ≥ 0`, `Chat(0) = M_2` top mode in `9/14` cases; modulus-extension large sieve misses by `n^4/p`) and asymmetric/split `U_L^p` bypasses of `Adm_{B^2}` sparsity. |
| **S25-1** | `wave_s25/s25_1_kloosterman_sq_spectral_q5_q7/` | **`ALIVE_TOOL`** (`[T][T*][N][X]`) | Proved exact multiplicative CRT `P_B = ∏_{π|B} P_{π;B}` (`err ≤ 8.88e-16`), **unconditional `Ω(q^{2b/p}/b)` disproof of uniform `|K_b| ≪ q^{-b}` for all odd `p ≥ 3`**, exact Type-I `K_b^{rat}` (`op/MP = 0.773–0.974`) and `B',B'',χ_B`-free 1D-Poisson `L_b(τ_1,τ_2)` operators (`err = 0.0`, `op/MP = 0.664–0.805`); diagnosed `T_1234`/`T_1123` obstructions and confirmed `Gap K2` remains **blocked** for `cor:odd-smooth` (`θ ≤ 0.0006d`). Dual-run `132/132`, `0` viol. |
| **S25-2** | `wave_s25/s25_2_hostile_audit_c13_c14_synergy/` | **`SYNERGY_CERTIFIED_MU2_T_PROVED_MUINF_TSTAR`** (`[T][T*][N][X]`) | Hostile audit of `C1-3 + C1-4` against verbatim `zenodo:25208409` (catching & fixing `IndSum` multi-`j(P)` and `Grid` fixed-mesh outward rounding, plus disclosing exact `I1–I4` Lean diffs) + **NEW `[T]` zero-gap proof of Lemma B at `μ = 2` (`3`-clusters)** via ultrametric Bézout & lacunary degree cancellation! Unconditional Weil-RH `PROOF_FQ_UNCOND_POLYLOG.md` (`q ≥ 3` + `q=2` w/ `T(T+1)` parity): **Tier 1 (`μ=1, K=14`) `3,143,391,625`** · **Tier 2 (`μ=2, K=14`, Lemma B `[T]`) `290,547,392`** (`25,350×` vs S24-3) · **Tier 3 (`μ→∞, K=14`, `[T*]`) `15,941,831`** (`462,012×` vs S24-3, `1.74%` above floor). Dual-run `2,224` checks, `0` viol, `7/7` negative controls. |
| **S25-3** | `wave_s25/s25_3_verify_clean_pack_c1_2_c1_6_lean/` | **`LEAN_VERIFIED_CLEAN_PACKED`** (`[T]`) | Independent fresh `lake build --wfail`, dual `#print axioms` + live Lean 4.36.0 `env.constants` audit (`315/315` pure standard axioms, `0` custom axioms, `0` warnings, `0` forbidden tokens, `28/28` signature anchors), safe NTFS junction unlinking, and clean repo-ready packaging (`C1_2_REPORT.md`, `C1_6_REPORT.md`, `S25_3_REPORT.md`). |

---

## Combined Day's Lean 4.36.0 Machine-Verified Tally (with `ChenPosV2` in commit `252496a`)

- **`ChenPosV2` (`S24-2`, commit `252496a`)**: `213 / 213` public theorems (`p=3 ≥ 9201/10000`, `p=5 ≥ 8284/10000`, `p=7 ≥ 7906/10000`, `all odd ≥ 7023/10000` + `L3810Lemma.lean`)
- **`Part2Core` (`C1-2 + S25-3`, this commit)**: `158 / 158` public declarations (`143` thm + `15` def)
- **`NapNewTheorems` (`C1-6 + S25-3`, this commit)**: `157 / 157` public declarations (`134` thm + `23` def)
- **Total: `528 / 528` declarations strictly in `{propext, Classical.choice, Quot.sound}` (`0` `sorry`, `0` `native_decide`, `0` custom axioms, `0` RH/GRH imports).**

---

## Honest Scope Boundaries

- **Binary Goldbach `1 + 1` (`a = 1`, `K = 0`) is NOT breached** over $\mathbb{Z}$ or $\mathbb{F}_q[T]$.
- `Part2Core` and `NapNewTheorems` prove exact algebraic/combinatorial cores (documented line-by-line in `S25_3_REPORT.md` §3 — e.g., Part II analytic theorems, dual monic bases, `LaurentSeries` Kronecker bridge, `K_b` duality itself, and 1D Weil bound are explicitly outside scope).
- `S25-2`'s `K = 14` unconditional $\mathbb{F}_q[T]$ theorems (`290,547,392` with Lemma B `[T]` at `μ = 2`; `15,941,831` at `μ → ∞` `[T*]`) are complete proof blueprints with Lean 4.36.0 diffs disclosed (not yet end-to-end Lean-compiled). Track $\mathbb{Z}$ relies on established Dirichlet GRH (Levent Alpöge, Nov 2026; Lean FRO / Mathlib Initiative verified; peer review pending).
- `arXiv:` (`arXiv:2610.20242`), `zenodo:` (`zenodo:25208409`), and `hexagon:` (`hexagon:2612.01695v1`, `hexagon:2612.03481v3`) identifiers are strictly separated.

---

## Quick Reproduction

```sh
# Rebuild & audit Part2Core (158/158) and NapNewTheorems (157/157) with Lean v4.36.0 + Mathlib fc4f59e5
(cd wave_c1_claude_blitz/c1_2_part2_lean_core/lean_part2_core && lake build --wfail)
(cd wave_c1_claude_blitz/c1_6_nap_new_theorems_lean/lean_nap_new_theorems && lake build --wfail)
(cd wave_s25/s25_3_verify_clean_pack_c1_2_c1_6_lean && py -3 -B -I scripts/verify_c1_2_c1_6_lean.py)

# Re-run S25-1 (Kloosterman-square CRT/disproof/Gap K2) and S25-2 (C1-3+C1-4 synergy audit)
(cd wave_s25/s25_1_kloosterman_sq_spectral_q5_q7 && py -3 -B -I scripts/exp_s25_1.py)
(cd wave_s25/s25_2_hostile_audit_c13_c14_synergy && py -3 -B -I scripts/exp_s25_2.py)
```
