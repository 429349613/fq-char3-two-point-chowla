# S24-2 Report: `ChenPosV2` Lean 4.36.0 Formalization & `L3808-3812` Replacement Lemma

- **Author:** `nap`
- **Verdict:** **`LEAN_CERT_VERIFIED`**
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build Result:** `lake build --wfail` → **0 errors, 0 warnings** across all **105 submodules + `ChenPosV2.lean`** (**106** files, **9,224** lines, **712.3 KiB**)
- **Axiom Purity:** **`213 / 213`** public theorems verified in `lean_chen_pos_v2/AXIOMS_LOG.txt`; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}` (**0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** `native_decide`, **0** custom axioms, **0** RH/GRH imports)
- **Epistemic Boundary:** `[T]` certified positivity-core arithmetic/combinatorics + self-contained `L3808-3812` Replacement Lemma; Part II analytic error budgets remain explicit `[T*]` hypotheses in `master_v2_of_budgets`.

> Note on academic framing: classic RH and Dirichlet GRH are proved (Alpöge, Nov 2026, Lean FRO verified; journal peer review pending). `ChenPosV2` is fully elementary and imports no RH/GRH statements.

---

## 1. Certified Headline Positivity Bounds (`ChenPos` v1 vs. `ChenPosV2`)

All `ChenPosV2` profiles use clean `M = 1000` discretization (`stepDen = 1000`, `MM_SCALE = 10^12`), `h0 = 496/1000`, `b0 = 2495/10000` (`5 * b0 > 1 ⇒ D_5 = ∅`), `B = 3738/10000`, `C = 4065/10000`, `A = 43/100 ≤ 45/100`, `rp = 7/1000`, `d = 1398/10000`, `z = 697/30000`, and `n_sub = 20` Appendix A subdivisions.

- **Geometry A** (`p = 3, 5, 7`): `r = 343/10000`, `l0 = 1944/10000`, `alpha = 16/10`, `beta = 112/100`.
- **Geometry B** (`all odd p ≥ 3`): `r = 336/10000`, `l0 = 1905/10000`, `alpha = 17/10`, `beta = 115/100`.

| Profile | `c` | Retained Rects | L6674-Deleted | `midSumQ` exact bound (`MM_SCALE = 10^12`) | `mid_ub` (`10^-6`) | `strip_ub` (`10^-6`) | Certified LB (`master_v2_*`) | Gain vs. v1 (`22/125 = 0.176`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ChenPos` v1 | `0.48` | — | — | — | — | — | `22/125 = 0.1760` (`127` thms) | `1.0000x` |
| **`p = 3`** | `0.492` | `1,756` | `7,959` | `28,660,730,342` | `28,661` | `11,245` | **`9201/10000 = 0.9201`** | **`5.2278x`** |
| **`p = 5`** | `0.482` | `4,058` | `14,265` | `59,093,377,350` | `59,094` | `26,670` | **`8284/10000 = 0.8284`** | **`4.7068x`** |
| **`p = 7`** | `0.476` | `5,231` | `16,010` | `70,739,934,082` | `70,740` | `33,946` | **`7906/10000 = 0.7906`** | **`4.4920x`** |
| **`all odd p ≥ 3`** | `0.460` | `8,800` | `16,097` | `102,783,893,924` | `102,784` | `46,038` | **`7023/10000 = 0.7023`** | **`3.9903x`** |

In every profile, `SmallMarksV2.low_ub_real_lt` proves `2 * D4ub * WubReal p.c < 1/1000000` (with true `Real.exp 1`). Exact rational comparison theorem `master_v2_gains_over_v1` certifies `> 5x` (`p = 3`), `> 4.7x` (`p = 5`), `> 4.49x` (`p = 7`), and `> 3.98x` (`all odd p ≥ 3`) over `22/125`. (Honest precision note: `all_odd` is `3.9903x`, meeting `≥ 0.70` with margin `+0.0023` while slightly below rounded `4.0x`.)

---

## 2. Module Architecture & Exact Metrics

- **11 reused `ChenPos` modules verbatim** (`namespace ChenPos`, only `import ChenPos.` → `import ChenPosV2.` and LF normalization; **1,471 lines**, **57 public theorems**):
  `PatternCore`, `PatternSmall`, `PatternWH`, `PatternUnion`, `PatternW`, `LogBounds`, `LogAux`, `SelbergG0`, `AppStripCheck`, `EqualDegCore`, `EqualDegRow`.
- **94 new `ChenPosV2` submodules + `ChenPosV2.lean`** (`namespace ChenPosV2`, **7,753 lines**, **156 public theorems**):

| File | Lines | Bytes | Role |
| --- | ---: | ---: | --- |
| `L3810Lemma.lean` | `481` | `26,212` | Self-contained `hexagon:2612.01695v1` `L3808-3812` Replacement Lemma (`l3800_K_identity`, `l3810_deriv_shift`, `l3810_count_le`) |
| `SmallMarksV2.lean` | `87` | `3,603` | `b0Cut = 2495/10000`, `D4ub_2495_lt < 2e-8`, parametric `WubQ`/`WubReal`, `low_ub_real_lt < 1e-6`, `small_marks_safety` |
| `RampV2Defs.lean` | `319` | `17,959` | `structure RampParams`, `Valid`, `p3Params`/`p5Params`/`p7Params`/`allOddParams`, `wRamp_supp`, `wRamp_eq_on_BC`, `wRamp_nonneg` |
| `RampV2Integral.lean` | `251` | `16,305` | `hasDerivAt_EposAnti`, `hasDerivAt_wAnti`, `wRamp_integral_total`, `wRamp_tail_le_H2` |
| `MidRectV2Defs.lean` | `260` | `10,026` | `M = 1000` grid, `l6674` deletion checkers, contiguous deleted-interval `RowBlock`, `checkChunk`, diagonal half-weight |
| `MidRectV2Sound.lean` | `585` | `32,993` | `dYpQ_ge_of_nat`, `JQ_eq`, **`l6674Safe_of_check`**, `delInterval_sound`, `rectSafeQ_of_check`, `rangeSumQ_le_of_checkChunk`, `rangeSumQ_split` |
| `MidV2{P3,P5,P7,AllOdd}C*.lean` | `2,240` | — | **76** pure-`ℕ` kernel-`decide` chunk files (`P3`: 12, `P5`: 17, `P7`: 20, `AllOdd`: 27) |
| `MidV2{P3,P5,P7,AllOdd}Total.lean` | `288` | — | **4** range-split sum aggregation files (`midSumQ_*_le`, `midSumQ_*_lt`) |
| `AppStripV2Defs.lean` | `168` | `9,123` | Generic `UReal`, `H2Real`, `tPt`, `TReal`, `J1Real`, `J2Real`, `LReal`, `I0Real..I3Real`, `stripBoundReal`, `TReal_le_TBoundQ` |
| `AppStripV2A.lean` | `423` | `49,632` | Shared Geometry A kernel certificates (`880` `I1` entries in `80`-entry chunks) |
| `AppStripV2B.lean` | `423` | `49,229` | Geometry B kernel certificates (`880` `I1` entries in `80`-entry chunks) |
| `AppStripV2{P3,P5,P7,AllOdd}.lean` | `506 × 4` | `144,629` | Pure-`ℕ` scaled `TBoundQ_J1` / `j2Nat` / `s1bUbs` kernel bounds proving `stripBoundReal_*_lt` |
| `MasterClosureV2.lean` | `90` | `5,080` | `master_v2_p3`, `master_v2_p5`, `master_v2_p7`, `master_v2_all_odd`, `master_v2_of_budgets`, `master_v2_gains_over_v1` |

---

## 3. Formalized `L3808-3812` Replacement Lemma (`ChenPosV2/L3810Lemma.lean`)

Proved completely from Mathlib primitives over any finite field `K` (`[Field K] [Fintype K] [DecidableEq K]`) of odd prime characteristic `p` (`hp : p.Prime`, `_hodd : Odd p`), arbitrary nonzero `lam : Kˣ`, any `E₀, J, A, C₀, D, R, F, t₂ : K[X]` with `E₀ * A + C lam * J * C₀ = F`, any irreducible `π : K[X]` with `¬ π ∣ D * R * F`, and any `ℓ : ℕ`:

```lean
theorem l3810_count_le :
    ((Finset.univ : Finset ((Fin ℓ → K) × (Fin ℓ → K))).filter (fun yz =>
      π ∣ wronsk ((E₀ + J * (t₂ + (toPoly yz.1) ^ p + X * (toPoly yz.2) ^ p)) * D)
            ((C₀ - C (lam⁻¹ : K) * A * (t₂ + (toPoly yz.1) ^ p + X * (toPoly yz.2) ^ p)) * R))).card
      ≤ 2 * (Fintype.card K) ^ (2 * ℓ - min ℓ π.natDegree)
```

Covers Case 1 (quadratic), Subcase 2a (linear, including `π = X`), and Subcase 2b using exact quotient-field Frobenius injectivity and explicit `l3800_K_identity` + `l3810_deriv_shift`. Note: only `p.Prime` is needed algebraically; `_hodd : Odd p` is retained to match the theorem specification.

---

## 4. Verification, Build Timing & Cleanliness

- **Kernel strategy:** Pure-`ℕ` `decide` throughout (no `native_decide`, no `Rat.gcd` kernel reduction bottlenecks). `AppStripV2{P3,P5,P7,AllOdd}` convert `I0`, `I1` (`TBoundQ_J1` + per-interval `s1bUbs`), and `I2` (`j2Nat`) to pure `ℕ` integer inequalities checked by `decide`; `set_option maxRecDepth 4096` is used locally on two `List.drop` checks (`s1bUbs_*_ok` and `strip_*_I1Q_le`, purely an elaborator depth option with zero axiom effect).
- **Batched build note:** Running ~80 concurrent `lean.exe` processes on Windows triggers concurrent read contention on toolchain `.olean.private`/`.ir` files. Compiling the `76` `MidV2` chunks in 6-target batches with `--wfail` succeeded with **0 errors, 0 warnings** on the first pass:
  - `AppStripV2{A,B}`: `~18s` each (built earlier in session with 0 errors, 0 warnings).
  - `AppStripV2{P3,P5,P7,AllOdd}` (`--wfail`): `51–52s` each (`61.46s` wall clock).
  - `76` `MidV2` chunks in 6-target batches (`--wfail`): `15–25s` per batch (~`5m 30s` total).
  - `4` `MidV2*Total` (`--wfail`): `13–14s` each.
  - Final `lake build --wfail` (`MasterClosureV2` `20s`, `ChenPosV2` `21s`): `51.32s` wall clock (`6022 jobs`).
- **`#print axioms` audit (`lean_chen_pos_v2/AXIOMS_LOG.txt`):**
  - `213 / 213` public theorems parsed; **`0`** unexpected/disallowed lines.
  - Distinct axioms used: `['Classical.choice', 'Quot.sound', 'propext']`.
  - Pure computational lemmas (`gAI0_len`, `gAI2_len`, `gAI2Logs_len`, `gBI0_len`, `gBI2_len`, `gBI2Logs_len`) use **0** axioms; all 8 `g*_ok` cert checks use only `[propext]`; `delInterval_sound` uses only `[propext, Quot.sound]`.
- **Static forbidden-token grep** (`sorry|admit|axiom|unsafe|native_decide|ofReduceBool|sorryAx|GRH|RiemannHypothesis`):
  - Comment-stripped code scan across all `106` Lean files: **`0` hits**.
  - Raw `Select-String` scan: `2` comment-only prose mentions (`AppStripCheck.lean:5` and `ChenPosV2.lean:113`, both stating `zero native_decide` / `Zero sorry`).
- **Encoding & Zero-PII:** All `106` Lean files + `AXIOMS_LOG.txt` + `S24_2_REPORT.md` are UTF-8 no-BOM with LF endings and `0` PII hits.
- **Directory hygiene:**
  - Read-only upstream references (`lean_fq_goldbach_full` and the local read-only Mathlib cache) were **never modified**.
  - Nothing was pushed to GitHub.
  - The temporary `lean_chen_pos_v2/.lake/` cache + build output (`7,195.3 MiB`) was removed post-verification to leave a clean ~`712 KiB` repo-ready source tree alongside `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, `AXIOMS_LOG.txt`, and `scripts/`.

## 5. Exact Rebuild & Audit Commands

```sh
cd lean_chen_pos_v2
lake build --wfail                         # Linux/macOS or with low job cap on Windows
# On Windows, to avoid concurrent toolchain .olean.private read contention,
# build MidV2*C* chunks in batches of 6 before `lake build --wfail`.
py -3 -B ../scripts/audit_axioms_and_grep.py
```

## 6. Scripts Retained (`scripts/`)

- `gen_chenpos_v2_certs.py` — reproducible generator for `MidV2*`, `AppStripV2*`, `MasterClosureV2.lean`, and `ChenPosV2.lean` (uses pure-`ℕ` kernel-`decide` certificates, zero `native_decide`).
- `audit_axioms_and_grep.py` — enumerates every public theorem/lemma across `ChenPos` and `ChenPosV2`, writes verbatim `#print axioms` output to `lean_chen_pos_v2/AXIOMS_LOG.txt`, and enforces allowed axioms + zero forbidden code tokens.
- `check_profiles.py` — parameter-profile sanity checker across `M = 500/1000` and `n_sub = 10/20/40`.
