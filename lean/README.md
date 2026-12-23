# Lean 4.36 Verification Suite (`OddTwin`)

Companion Lean `4.36.0` (Mathlib4 commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization for
*On Twin Primes and Goldbach Representations over Finite Fields* (`paper/all-finite-fields-twin-goldbach/`).

## Theorem 1.1

The [standalone archive](../paper/all-finite-fields-twin-goldbach/FullPaper11.zip) contains the complete proof of the four conclusions of Theorem 1.1. Start with `src/Readback11.lean` for the expanded statement and `src/Paper11.lean` for `Article.theorem_1_1`. The only type class arguments are `Field F` and `Fintype F`. [Reproduction instructions](../paper/all-finite-fields-twin-goldbach/VERIFICATION.md) cover the source rebuild and kernel replay.

The commands below check the separate `OddTwin` development. Its `Core/UnifiedMainTheoremClosure.lean` records conditional implications. See the [claim ledger](../paper/all-finite-fields-twin-goldbach/claim_ledger.md) for the relationship between the projects.

## Build and Transitive Axiom Audit

```bash
lake --wfail build OddTwin AxiomsCheck
lake env lean -DwarningAsError=true AxiomsCheck.lean
lake env lean -DwarningAsError=true tests/ReflectionInterfaces.lean
lake env lean -DwarningAsError=true tests/EightBoxInterfaces.lean
```

- **Top-level umbrella:** `OddTwin.AllFiniteFields` (re-exported by `OddTwin.lean`)
- **Scope:** 553 publicly audited transitive modules across `OddTwin.*`, `CslibFrontier.*`, `HayesCharacters.*`, 9,106 audited declarations, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. Every audited declaration depends strictly on subsets of `{propext, Classical.choice, Quot.sound}`.

## Eight-box interfaces

The [signed-square audit](tests/EightBoxInterfaces.md) describes the corrected
first-variable transport, its [desk compatibility test](tests/EightBoxInterfaces.lean)
and the remaining analytic hypotheses. The two test files are outside the
umbrella declaration count.

## Reflection interfaces

[The support audit](tests/ReflectionInterfaces.md) explains the two ordered-box
premises for Proposition 2.6. The regression checks run separately from the
umbrella audit. Its declaration count does not include the test file.

## Third-Party Attribution

- `HayesCharacters/` is ported to Lean 4.36 and generalized from `ZMod 3` to arbitrary finite fields `F` from Ruiyi Zhang's Apache-2.0 library [`ryzfsu/hayes-characters-square-root-bound`](https://github.com/ryzfsu/hayes-characters-square-root-bound) (DOI `10.5281/zenodo.24936052`); see `vendor/hayes-characters/LICENSE`.
- `CslibFrontier/` provides Stepanov auxiliary-polynomial and polynomial-derivative infrastructure used for the unconditional grouped-Pellet cancellation lemmas.
