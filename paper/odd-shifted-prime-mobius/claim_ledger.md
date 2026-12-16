# Claim-by-Claim Verification Ledger (Paper A)

This ledger maps every main result in `main.tex` (*Uniform Shifted-Prime M\"obius Cancellation and Bilinear Factor Operators over Fixed Odd Finite Fields*) to its proof section, classical external inputs, and zero-float Python 3.14 finite/certificate verification scripts. **No theorem in this paper has yet been formalized in Lean 4** (formalization is planned as a subsequent step).

| Paper Result | Scope & Field | Proof Sections | Classical Inputs | Exact Python 3.14 Checks (0 Failures) |
|---|---|---|---|---|
| **Theorem 1.1** (`thm:main-odd`: Uniform shifted-prime & Goldbach-reflection $\mu, \lambda_{\mathrm{L}}$ cancellation $O_{q,\varepsilon}(n^{-1/2+\varepsilon})$, plus rough four- and five-prime layers $T_4(\kappa), T_5(\kappa)$) | Every fixed odd $\mathbb{F}_q[T]$ ($q = p^k$, $p \ge 3$), all admissible $(\lambda_0, h)$ | §§2–5 | Mixed Hayes Weil--Rhin (`Weil1948`, `Hayes1965`, `Rhin1972`, `Gorodetsky2020`) | `verify_s278_cartier_and_kh_f3.py` (`797,160` monic polynomials over $\mathbb{F}_3[T]$; Suites `kernel`, `spectrum`, `determinant`; SHA-256 `3a2f50279dea84a641c09e692afe8ea368d9fec012c3e0239f8ba4310b126c48`) |
| **Theorem 1.2** (`thm:kh-op`: Unweighted bilinear factor operator $\|K_h\|_{\mathrm{op}} \ll_{q,c,\varepsilon} q^{n/2}n^{-1/2+\varepsilon}$, off-diagonal Schatten-4 $Q_a \ll_{q,c,\varepsilon} q^{2n}n^{-2+\varepsilon}$, and arbitrary power saving $n^{-A}$ on $K_{\mathrm{hit}}$) | Every fixed odd $\mathbb{F}_q[T]$, $cn \le a \le (1/2-c)n$ | §6 (using §§2–5) | Mixed Hayes Weil--Rhin | `verify_s278_cartier_and_kh_f3.py` (Suites `kernel`, `spectrum`, `determinant`) |

## Explicit Non-Claims (Boundaries)
- Binary Goldbach $1+1$ ($\#\{P \in \mathcal{P}_n : h - P \in \mathcal{P}_n\} > 0$) is **not** proved; Theorem 1.1 resolves the parity-breaking signed correlation for $\mu$ and $\lambda_{\mathrm{L}}$ at all admissible shifts, whereas separating $1$ from $3$ prime factors on the odd side remains open.
- Exponential saving in $n$ for the full unweighted operator norm $\|K_h\|_{\mathrm{op}}$ (as opposed to power saving $n^{-1/2+\varepsilon}$ on $\|K_h\|_{\mathrm{op}}$ and arbitrary power saving $n^{-A}$ on $K_{\mathrm{hit}}$) is **not** proved.
- Characteristic $2$ ($\mathbb{F}_{2^k}[T]$) is **not** covered verbatim here because the elementary fourth-moment determinant step uses $2 \in \mathbb{F}_q^\times$ (noted explicitly in the paper).
- Lean 4 formalization has **not** yet been carried out for the results of this paper.
