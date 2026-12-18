module

public import OddTwin.Certs.QuadratureRounding

/-! Exact integer model of the universal post-breach polynomial grid. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPolynomialGrid

def D : ℤ := 10^9
def Q : ℤ := 30000000
def aQ : ℤ := 385053 * 30
def bQ : ℤ := 1476763 * 3
def c38 : ℤ := 375000000

def phis : Array ℤ :=
  #[570880, 118350, 44124, 16143, 202, -10564, -13591, -15292, -15627, -14926,
    -13511, -12212, -10858]

def knotLo (i : ℕ) : ℤ := (96 + (i : ℤ)) * D / 288
def knotHi (i : ℕ) : ℤ := ceilDiv ((96 + (i : ℤ)) * D) 288

def phi (i : ℕ) (x : ℤ) : ℤ :=
  if i < 12 then
    let a := phis[i]?.getD 0
    let step := phis[i+1]?.getD 0 - a
    (step * 8640) * x + (30 * (a - step * (96 + (i : ℤ)))) * D
  else 0

def xSegment (i : ℕ) : ℤ × ℤ × ℤ :=
  if i < 12 then (knotLo i, knotHi (i+1), 64) else (c38, ceilDiv (3 * D) 7, 768)

def xSlab (i k : ℕ) : ℤ × ℤ :=
  let (lo, hi, n) := xSegment i
  (lo + (hi-lo)*(k : ℤ)/n, lo + (hi-lo)*((k : ℤ)+1)/n)

def yTop (x X : ℤ) : ℤ :=
  let h := min (4*X-D) (ceilDiv (3*D-2*x) 5)
  if c38 ≤ x then min h (max (ceilDiv (9*D-14*x) 8) (ceilDiv (3*D-x) 6)) else h

def insertNode (z : ℤ) : List ℤ → List ℤ
  | [] => [z]
  | y :: ys => if z ≤ y then z :: y :: ys else y :: insertNode z ys

def yNodes (x top : ℤ) : List ℤ :=
  let uniform := (List.range 193).map fun j => x + (top-x)*(j : ℤ)/192
  let split := ((List.range 12).flatMap fun i => [knotLo i, knotHi (i+1)]).filter
    (fun z => decide (x < z ∧ z < top))
  split.foldl (fun ys z => insertNode z ys) uniform

def branchCrosses (j : ℕ) (y Y : ℤ) : Bool :=
  if j = 12 then decide (c38 < Y) else decide (y < c38 ∧ y < knotHi (j+1) ∧ knotLo j < Y)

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

def cellFraction (i : ℕ) (x X y Y : ℤ) : ℤ × ℤ :=
  let d := D-2*X
  let dd := D-3*X+y
  let wedge := d*dd + max 0 (Y-2*d)*dd + max 0 (X-2*dd)*d
  (polynomialNum (10^22) (X-x) (Y-y) (maxCorners i x X y Y) wedge,
    polynomialDen Q x y d dd)

def slabCells (i k : ℕ) : List (ℤ × ℤ) :=
  let (x, X) := xSlab i k
  let top := yTop x X
  if top ≤ x ∨ X ≤ x then []
  else
    let ys := yNodes x top
    (ys.zip ys.tail).filter (fun (y,Y) => y < Y)

def slabTranscript (i k : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  let (x,X) := xSlab i k
  (slabCells i k).map fun (y,Y) =>
    let (n,d) := cellFraction i x X y Y
    (y,Y,n,d)

end OddTwin.Certs.Quadrature.UniversalPolynomialGrid
