module

public import OddTwin.Certs.QuadratureLogModel

/-!
# Exact pre-breach logarithmic cell model

The alpha-zero model restores the uncut vertical upper endpoint used by
`verify_merged_clean_bounds.py`, part 3c. The existing horizontal slabs,
vertical knot insertion, kernel, and logarithmic cell fraction are
shared unchanged. No discrepancy or prime-pair statement is made.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPreBreach

open UniversalPolynomialGrid (D xSlab yTop yNodes)

/-- The upper grid endpoint before the breach cut is applied. -/
def preTop (x X : ℤ) : ℤ := min (4 * X - D) (ceilDiv (3 * D - 2 * x) 5)

/-- The old post-breach upper endpoint never exceeds the pre-breach one. -/
theorem postTop_le_preTop (x X : ℤ) : yTop x X ≤ preTop x X := by
  unfold yTop preTop
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- The source variable-length vertical grid, with its additional inserted knots. -/
def preSlabCells (i k : ℕ) : List (ℤ × ℤ) :=
  let (x, X) := xSlab i k
  let top := preTop x X
  if top ≤ x ∨ X ≤ x then []
  else
    let ys := yNodes x top
    (ys.zip ys.tail).filter (fun (y,Y) => y < Y)

/-- The logarithmic price transcript of a pre-breach slab. -/
def preSlabTranscript (i k : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  let (x,X) := xSlab i k
  (preSlabCells i k).map fun (y,Y) =>
    let (n,d) := UniversalLogGrid.cellFraction i x X y Y
    (y,Y,n,d)

/-- The actual rational price sum of one pre-breach slab. -/
def preSlabCost (s : ℕ × ℕ) : ℚ :=
  ((preSlabTranscript s.1 s.2).map fun (_,_,n,d) => (n : ℚ) / (d : ℚ)).sum

/-- Integer ceilings applied before summing the cell prices, as in the source. -/
def preSlabRounded (i k : ℕ) : ℤ :=
  (preSlabTranscript i k).foldl (fun t (_,_,n,d) => t + ceilDiv n d) 0

/-- An unchanged vertical endpoint makes the complete cell transcript unchanged. -/
theorem preSlabTranscript_eq_of_top (i k : ℕ)
    (h : preTop (xSlab i k).1 (xSlab i k).2 = yTop (xSlab i k).1 (xSlab i k).2) :
    preSlabTranscript i k = UniversalLogGrid.slabTranscript i k := by
  unfold preSlabTranscript UniversalLogGrid.slabTranscript preSlabCells UniversalPolynomialGrid.slabCells
  generalize he : xSlab i k = xX at h ⊢
  obtain ⟨x, X⟩ := xX
  dsimp only at h ⊢
  rw [h]

/-- A directly evaluable block total for the only changed horizontal band. -/
def roundedHighBlock (first count : ℕ) : ℤ :=
  ((List.range count).map fun j => preSlabRounded 12 (first+j)).sum

end OddTwin.Certs.Quadrature.UniversalPreBreach
