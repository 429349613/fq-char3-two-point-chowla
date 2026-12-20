# Odd-Characteristic `AS-Gauss` (Lean 4.36.0), Four Audited Function-Field Theorems & Waves S1–S14 Obstruction Atlas

**`nap`** (`@CappuChira`)  
Release module `05-fq-odd-asgauss-and-refereed-theorems` · `leanprover/lean4:v4.36.0` · `mathlib4@fc4f59e5` · pure-stdlib Python 3 (`python -B -I`) · Tectonic `0.17.0`

This standalone release module packages four hostile-referee-audited function-field theorems (with compiled PDF), a source-only Lean `v4.36.0` formalization of Theorem `AS-Gauss` and its algebraic companions (`135/135` declarations on `{propext, Classical.choice, Quot.sound}`), four deterministic pure-stdlib Python verification suites, the complete Wave S14 investigation reports, and a consolidated Waves S1–S14 obstruction atlas covering both $\mathbb{F}_q[T]$ and $\mathbb{Z}$.

---

## Contents

| Path | Description | Status / Key Metrics |
|---|---|---|
| [`paper/main.tex`](paper/main.tex) · [`paper/main.pdf`](paper/main.pdf) | Four audited function-field theorems (Polymath8-style Notation table, full proofs, verified bibliography) | `17` pp., Tectonic `EXIT=0`, `0` undefined refs/citations, `0` missing glyphs |
| [`lean/`](lean/) · [`lean/README.md`](lean/README.md) · [`lean/AXIOMS_LOG.txt`](lean/AXIOMS_LOG.txt) | Standalone source-only Lean `v4.36.0` `ASGauss` library (**no `.lake/` artifacts**) | `25` `.lean` files (`3,001` lines, max `159` L/file), `135/135` standard axioms, `0 sorry` |
| [`scripts/`](scripts/) · [`results/`](results/) | 4 standalone deterministic pure-Python verification & hostile-audit scripts + regenerated JSON outputs | `4/4` `EXIT=0` via `python -B -I`, zero external deps |
| [`reports/S14_1_REPORT.md`](reports/S14_1_REPORT.md) | Wave S14-1: $\mathbb{F}_{q^n}^*$ single-group twin master formula audit | `RETIRE_FQN_MASTER` (`[T][N][X]`; `g sqrt(n)` Parseval barrier) |
| [`reports/S14_2_REPORT.md`](reports/S14_2_REPORT.md) | Wave S14-2: `Theorem AS-Gauss` hostile audit & Lean 4.36.0 formalization | `ERRATUM_FOUND` / `ALIVE_TOOL` (`[T][N][X]`) |
| [`reports/S14_3_REPORT.md`](reports/S14_3_REPORT.md) | Wave S14-3: Independent hostile referee audit of `KUZ-Th(Q_0)`, Branch-I, `S_Mob`, `S5.2-1` | `DOWNGRADES_ISSUED` -> 4 repaired `[T]` (`[T][T*][N][X]`) |
| [`reports/S14_4_REPORT.md`](reports/S14_4_REPORT.md) | Wave S14-4: $\mathbb{F}_q[T] \to \mathbb{Z}$ `1+1` cross-domain migration under proved RH/GRH | `DEAD_ON_ARRIVAL_Z` (with `ALIVE_TOOL_Z` sub-engines) |
| [`reports/OBSTRUCTION_ATLAS_S1_S14.md`](reports/OBSTRUCTION_ATLAS_S1_S14.md) | Compact atlas of Waves S1–S14 retired corridors (`50` `fq` + `40` `z` entries) | Zero-PII consolidated banlist |

---

## Four Audited Theorems (`paper/main.pdf`)

1. **`Theorem KUZ-Th(Q_0)` (`[T]`)** — Unconditional finite-level adelic Kuznetsov bound for all fixed odd $q = p^{f_0} \ge 3$, coprime monic factorizations $Q_0 = r_0 s_0$ (including non-squarefree levels), cusps $(\infty,\infty)$ and $(\infty, 1/s_0)$, and $(h, Q_0) = 1$, with zero oldform or $\tau(Q_0)$ loss. Depends on Drinfeld–Lafforgue ($\theta = 0$), Casselman, and Moeglin–Waldspurger II.1.12; necessity of $q$-dependence proved ($\sim q/2$ ratio).
2. **`Branch-I Rigidity` (`[T]`, `u >= 3/8` rows for `p >= 11` `[T*]`)** — Three-part algebraic rigidity theorem isolating $r_{\max} = m/(p-1)$ in Cartier-kernel shifts (invariance uniqueness, $\mathfrak{R}_0^k$ decoupling dichotomy, $Q^k \mid W$ Teichmüller dichotomy) plus exact rational closure maps across the `134` open odd fields $q < 719$ ($125$ primes + $9$ proper powers, $p \ge 5, q \ne 625$).
3. **`Theorem S_Mob` (`[T]`) & Wedge Corollary (`[T*]`)** — Unconditional degree-$(p-1)$ Weil–Carlitz–Uchiyama reduction and $Q_2$-averaging bound for $Q_2^p \pi_* \mid K(t_2)$ (all odd $q \ge 3$, including $p = 3$). Conditionally combined with `hexagon:2612.01695v1`, improves the Branch-I exclusion boundary to $(2p-1)/((p-1)(2p-3))$ (`9/28` at $p=5$, `13/66` at $p=7$).
4. **`Theorem S5.2-1` (repaired, `[T]`)** — Unconditional $h=1$ Type-I $L^2$-BDH bound via exact $\mathbb{F}_q[T]$ reciprocity and Weil's bound (squarefree $A_1$ for all $q \ge 2$; arbitrary $A_1$ for odd $q \ge 3$), reaching $\gamma < \min(2\alpha, 2 - 3\alpha)$ (peak $\gamma_{\max} = 4/5$ at $\alpha = 2/5$) and covering `100%` of $T_5^{\mathrm{surv}}$ and $T_7^{\mathrm{surv}}$ for $h = 1$ smooth $A_2$.

---

## Errata Summary (Hostile Audit Repairs)

| Target | Issue Identified in Earlier Draft | Status & Exact Repair |
|---|---|---|
| **`S5.2-1`** | Unfixed main term subtracted $q^{y_0}/\varphi(M)$ instead of $q^{y_0}/|M|$ — **false** (`[X]`) at $(\alpha,\gamma) = (2/5, 3/4)$ (gap $+1/20$ from $T \mid M$). Companion `S5-2` optimization imposed $u + 6\alpha \le 3$ globally, deleting `s_2` and overstating `min(2 - 3 alpha - gamma)` by `2.5x`. Reciprocity sign flipped `Q_1 - Q_2` vs `Q_2 - Q_1`; `q^{2x-c} \ll q^{x+c}` failed for `x > 2c`. | **Repaired (`[T]`):** Main term fixed to $q^{y_0}/|M|$ (or $\#\{A_2:(A_2,M)=1\}/\varphi(M)$), global margin corrected **`1/16 -> 1/40 = 0.0250`** at `(3/8, 9/20)` (`1 - alpha/2 - gamma`: `5/32 -> 3/20`), sign & divisor count fixed. |
| **`KUZ-Th(Q_0)`** | `Lemma A3` peeled `b_0 | (e, s_0 c)`, yielding $\Kl_{s_0 c}(m\overline{r_0} h, n)$ instead of $\Kl_{s_0 c}(m\overline{r_0}, hn)$ (counterexample $\Kl_{T^2}(T^2,1)=0 \ne q\Kl_T(1,1)$). Also `d_mod >= 1/2` boundary, undefined `xi`, and `(1+2 d_mod)` loss wording. | **Repaired (`[T]`):** Pulled unitary $e_{r_0}(n\overline{s_0})$ out and peeled `b_0 | (a', s_0 c)`; added `d_mod >= 0` check, fixed `chi_f`, disclosed `(1+2 d_mod)` and mandatory $q$-dependence (`Remark 3.5`). |
| **`Branch-I`** | Five omitted hypotheses: `D` squarefree, `(D, R) = 1`, `(B, K_k) = 1` & `B nmid R_0'`, `Q` squarefree, `d_U >= (k+1) deg Q` (else `1/4 != 1/5`), and `B nmid Q'`; Teichmüller lifts needed for `deg Q >= 2`; typo `k=1..p-2`. | **Repaired (`[T]`/`[T*]`):** All hypotheses restored explicitly, typo fixed to `2 <= k <= p-1`, `u >= 3/8` dependency on `hexagon:2612.01695v1` `Remark 5.3` disclosed (`r=3/7` without it closes `63/134`; `r=1/2` closes `134/134`). |
| **`S_Mob`** | Prefactor dropped `q^{-d_*}` (`q^{-l-d_*} -> q^{-l-2d_*}`, actually **sharpening** bounds by `q^{-d_*}`); omitted explicit `W(JD, AP) != 0` hypothesis, `W = 0` subcase in `pi_* | Q_2`, and `+Res_pi = +Tr` sign clarity. | **Repaired (`[T]`/`[T*]`):** All missing hypotheses and subcases added; exact `q^{-l-2d_*}` propagated; `T_5(5/16)` exclusion error confirmed (`-11/84`, `-1/16`). |
| **`AS-Gauss` `f_{x^p}`** | Claimed `f_{x^p}(C) = f_x(C)` for arbitrary nontrivial additive character `psi_0` over `F_q` — **false** (`[X]`) for non-prime `F_{p^r}` (`r >= 2`) whenever `psi_c` has `c notin F_p` (`30/60` `F_9`, `24/60` `F_25`, `19/60` `F_49` failures). | **Repaired (`[T]`, Lean):** Exact condition is `Frob_p`-invariance of `psi_0` (`c in F_p^*`); all three laws (`fChar_frobenius_p`, `fChar_frobenius_twisted`, `fChar_frobenius_q`) proved in Lean `CharacterCore.lean`. |

*(Additional `S14-2` edge-case notes: `S2R-2` Schur compression requires constant $h \in \mathbb{F}_q^\times$ [`39/39` failure at $h = T+1$], $\deg M_1 = \deg M_2$, and $\det H_w \ne 0$; Euler-trace sharpness at $x = T^{c/2}$ is $-a_{c-1}$, not $1$.)*

---

## Epistemic Tiers

- **`[T]`** — Rigorously proved theorem, lemma, exact rational inequality, or Lean `v4.36.0` kernel-checked declaration (external textbook theorems explicitly disclosed).
- **`[T*]`** — Conditional on cited unreviewed preprints (notably `hexagon:2612.01695v1`, explicitly labeled on its landing page as primarily AI-generated with no human-checked parts; or 2026 Chowla preprints noted in `S14_4_REPORT.md`).
- **`[N]`** — Exact deterministic finite-field / integer computation (zero Monte Carlo), cited solely as verification or counterexample evidence.
- **`[X]`** — Refuted claim, counterexample, erratum, or structural obstruction.

---

## Quick Verification & Reproduction

All commands run from inside `05-fq-odd-asgauss-and-refereed-theorems/`:

```sh
# 1. Run all 4 pure-stdlib Python verification suites (write to results/*.json, EXIT=0)
python -B -I scripts/exp_s14_1_fqn_master.py
python -B -I scripts/audit_s14_2_as_gauss.py
python -B -I scripts/referee_s14_3_independent.py
python -B -I scripts/exp_s14_4_z_migration.py

# 2. Rebuild paper/main.pdf with Tectonic (optional; prebuilt PDF included)
(cd paper && tectonic main.tex)

# 3. Rebuild standalone Lean 4.36.0 ASGauss library (sequentially; see lean/README.md)
(cd lean && lake exe cache get && lake build ASGauss)
```

*(On Windows, replace `python` with `py -3`, and build the 24 `ASGauss.*` modules sequentially before `ASGauss` to avoid parallel OOM — exact loop in [`lean/README.md`](lean/README.md).)*

---

## 2026 RH / GRH Calibration & Identifier Discipline

- **Classical RH and Dirichlet GRH over $\mathbb{Z}$**: Treated per 2026 status as proved (Levent Alpöge, Nov 2026; Lean FRO and Mathlib Initiative confirmed compilation under standard axioms; formal journal peer review pending). None of the four function-field theorems in `paper/main.pdf` or the `ASGauss` Lean library depends on RH/GRH over $\mathbb{Z}$.
- **Strict Identifier Separation**: `arXiv:` IDs (`arXiv:1402.0811`, `arXiv:1810.00483v2`, `arXiv:2309.08522v1`, `arXiv:2404.04239v3`, `arXiv:2505.00653`, `arXiv:2607.24311`, `arXiv:2610.20242v2`, `arXiv:2611.28392v1`, `arXiv:2611.29075`) and `hexagon:` IDs (`hexagon:2611.00530v1`, `hexagon:2611.01394v1`, `hexagon:2612.00686v1`, `hexagon:2612.00985v2`, `hexagon:2612.01695v1`, `hexagon:2612.01824v1`, `hexagon:2612.02251v1`, `hexagon:2612.02389`) are strictly distinguished throughout.

## License

MIT License — Copyright (c) 2026 `nap` (`@CappuChira`).
