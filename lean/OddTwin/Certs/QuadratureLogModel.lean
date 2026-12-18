module

public import OddTwin.Certs.QuadraturePWLModel
public import OddTwin.Certs.QuadratureLogNet

/-! Universal post-breach logarithmic quadrature. The actual source
coordinates are shared with the universal polynomial model, but all kernel
coefficients and affine marks are independently specified here. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalLogGrid

open UniversalPolynomialGrid (D Q xSlab slabCells branchCrosses)

def aQ : ℤ := 384491 * 30
def bQ : ℤ := 1472549 * 3
def L : ℤ := 10^12

def phis : Array ℤ :=
  #[557405, 115149, 42607, 15256, -340, -10749, -13635, -15220, -15469,
    -14712, -13271, -11964, -10558]

def phi (i : ℕ) (x : ℤ) : ℤ :=
  if i < 12 then
    let a := phis[i]?.getD 0
    let step := phis[i+1]?.getD 0 - a
    (step * 8640) * x + (30 * (a - step * (96 + (i : ℤ)))) * D
  else 0

def maxCorners (i : ℕ) (x X y Y : ℤ) : ℤ :=
  let px := phi i x
  let pX := phi i X
  ((List.range 13).foldl (fun m j =>
    if branchCrosses j y Y then
      let py := phi j y
      let pY := phi j Y
      max m <| max
        (max (cornerNumerator Q D aQ bQ x y px py).natAbs
          (cornerNumerator Q D aQ bQ x Y px pY).natAbs)
        (max (cornerNumerator Q D aQ bQ X y pX py).natAbs
          (cornerNumerator Q D aQ bQ X Y pX pY).natAbs)
    else m) 0 : ℕ)

def ratioUnits (n d : ℤ) : ℤ :=
  let idx := 512*n/d
  OddTwin.Certs.logGridFastUpperUnits idx.toNat + ceilDiv ((512*n-idx*d)*L) (idx*d)

def cellFraction (i : ℕ) (x X y Y : ℤ) : ℤ × ℤ :=
  let d := D - 2*X
  let dd := D - 3*X + y
  let br := L +
    (if 2*d < Y then ratioUnits (Y-d) d else 0) +
    (if 2*dd < X then ratioUnits (X-dd) dd else 0)
  (polynomialNum (10^22) (X-x) (Y-y) (maxCorners i x X y Y) br,
    logarithmicDen Q x y d L)

def slabTranscript (i k : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  let (x,X) := xSlab i k
  (slabCells i k).map fun (y,Y) =>
    let (n,d) := cellFraction i x X y Y
    (y,Y,n,d)

end OddTwin.Certs.Quadrature.UniversalLogGrid
