module

public import OddTwin.RepairedAll
public import OddTwin.Core.HayesWeilRHZMod3
public import OddTwin.Core.HayesWeilRHAll
public import OddTwin.Core.RoughDiscrepancy
public import OddTwin.Core.Char3UnsignedAndGrid
public import OddTwin.Core.Char3SingleRowAndReflection
public import OddTwin.Core.Char3ConcreteUnsigned
public import OddTwin.Core.Char3ReflectionEngine
public import OddTwin.Core.Char3SingleRowEngine
public import OddTwin.Core.Char3UnsignedClosure
public import OddTwin.Core.Char3Prop33Closure
public import OddTwin.Core.Char3Prop33Final
public import OddTwin.Core.Char3Prop33Complete
public import OddTwin.Core.Char3Prop33EndToEnd
public import OddTwin.Core.Char3Prop26Closure
public import OddTwin.Core.Char3Prop26Final
public import OddTwin.Core.AllOddExistenceBridge
public import OddTwin.Core.AllOddExistenceClosure
public import OddTwin.P5.BaselineHayesRadiusSealed
public import OddTwin.P5.GeneralOddBranchII
public import OddTwin.P5.GeneralOddProp23Closure
public import OddTwin.Track2.All
public import OddTwin.Track3.All
public import OddTwin.Track4.All

/-!
Top-level verification umbrella for *On Twin Primes and Goldbach Representations
over Finite Fields* (`OddTwin.AllFiniteFields`).

Imports all machine-checked components across `OddTwin`, `CslibFrontier`, and
`HayesCharacters`:
- All-finite-field Hayes Weil-RH square-root bound (`ClassicalHayesWeilRH F`)
- Characteristic-three rough discrepancy, unsigned divisor sieve, syzygy-lattice
  and single-row engines, Heath--Brown and fourth-moment reflection engines
- Conservative stratified quadrature and semiprime repair certificates
  with explicit analytic transfer hypotheses. The eight-box estimate requires
  the signed complement-square transport on the eight retained boxes.
- Fixed-shift period packing, denominator-CRT, and rank-adapted rough majorants
- Large-odd Schur--Weyl and Sawin-margin assembly (`q >= 1087`, `q = 625`)
- Finite-level `K_4` bootstrap, hyperbola polytope geometry, and `E(q) < 1`
  implications for uniform twin primes and binary Goldbach
- Repaired cubic discriminant and pro-etale affine chart lift amalgamation.
-/
