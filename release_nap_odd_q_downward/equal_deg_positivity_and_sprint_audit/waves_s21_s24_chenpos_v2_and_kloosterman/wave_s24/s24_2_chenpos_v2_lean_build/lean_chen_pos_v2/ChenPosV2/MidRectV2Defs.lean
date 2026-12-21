import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chen §19.3 Middle-Square Rectangle Definitions — V2 (`M = 1000`, `L6674`, half-diag) (Author: nap)
Parametric in `(pChar : Option ℕ, cNum : ℕ, h0Idx : ℕ)` at grid step `1/1000` (`L_DEN = 10^7`,
`ε = 1/10000`, `om = 71/125 = 568/1000`, `MM_SCALE = 10^12`).
Includes generalized `L6674` deletion predicate, diagonal weight `1/2`, and fast monotone
interval-deletion row completeness checking (proves all `32,896` pairs in `O(rows)`!).
-/

open scoped BigOperators

namespace ChenPosV2

abbrev stepDen : ℕ := 1000
abbrev kUnit : ℕ := 10000
abbrev lDen : ℕ := 10000000   -- stepDen * kUnit = 10^7
abbrev epsU : ℕ := 1000       -- (1/10000) * lDen
abbrev e45U : ℕ := 4499000    -- (45/100) * lDen - epsU
abbrev omNum : ℕ := 71        -- 568/1000 = 71/125
abbrev omDen : ℕ := 125
abbrev mmScale : ℕ := 1000000000000  -- 10^12

/-- Exact rational parameters of rectangle `(i, j)` at step `1/1000` (`c = cNum / 1000`). -/
def dYpQ (pChar : Option ℕ) (i : ℕ) : ℚ :=
  let a : ℚ := (i : ℚ) / 1000
  let b : ℚ := ((i + 1 : ℚ) / 1000)
  let base : ℚ :=
    match pChar with
    | some p => max ((1 + a) / 4) ((1 + ((p : ℚ) - 2) * a) / (p : ℚ))
    | none => (1 + a) / 4
  min (1 - 2 * b) base - 1 / 10000

def dkQ (i : ℕ) : ℚ :=
  (((lDen - i * kUnit + epsU + 1) / 2 : ℕ) : ℚ) / lDen

def dYpN (pChar : Option ℕ) (i : ℕ) : ℕ :=
  let au := i * kUnit
  let bu := (i + 1) * kUnit
  let base :=
    match pChar with
    | some p => max ((lDen + au) / 4) ((lDen + (p - 2) * au) / p)
    | none => (lDen + au) / 4
  min (lDen - 2 * bu) base - epsU

def R1Q (pChar : Option ℕ) (i j : ℕ) : ℚ :=
  (((min ((lDen - 2 * ((j + 1) * kUnit)) / 6) ((199 * dYpN pChar i) / 100)) : ℕ) : ℚ) / lDen

def R1N (pChar : Option ℕ) (i j : ℕ) : ℕ :=
  min ((lDen - 2 * ((j + 1) * kUnit)) / 6) ((199 * dYpN pChar i) / 100)

def dkN (i : ℕ) : ℕ := (lDen - i * kUnit + epsU + 1) / 2

def dXpN (pChar : Option ℕ) (i j : ℕ) : ℕ :=
  let ll := j * kUnit
  let ee := (j + 1) * kUnit
  min ll (lDen - 2 * ee - 2 * R1N pChar i j - 2) - epsU

def dXpQ (pChar : Option ℕ) (i j : ℕ) : ℚ := (dXpN pChar i j : ℚ) / lDen

def JQ (cNum : ℕ) (a b : ℚ) : ℚ :=
  let c : ℚ := (cNum : ℚ) / 1000
  ((b - c) * |b - c| - (a - c) * |a - c|) / 2

def DQ (t d : ℚ) : ℚ := max (1 / t) ((71 / 125 : ℚ) / d)

def jN (cNum i : ℕ) : ℕ :=
  let au := i * kUnit
  let bu := (i + 1) * kUnit
  let cu := cNum * kUnit
  if bu ≤ cu then (cu - au) * (cu - au) - (cu - bu) * (cu - bu)
  else if cu ≤ au then (bu - cu) * (bu - cu) - (au - cu) * (au - cu)
  else (bu - cu) * (bu - cu) + (cu - au) * (cu - au)

/-- Deletion predicates in exact `ℕ` (`lDen = 10^7` units). -/
def delRule4 (i j : ℕ) : Bool :=
  decide (6 * lDen + epsU ≤ 8 * (i * kUnit) + 5 * (j * kUnit))

def delOddBand (i j : ℕ) : Bool :=
  decide (4 * ((i + 1) * kUnit) + epsU ≤ lDen + j * kUnit)

def delRowMult (pChar : Option ℕ) (i j : ℕ) : Bool :=
  match pChar with
  | some p => decide (3 ≤ p ∧ p * ((i + 1) * kUnit) + epsU ≤ lDen + (p - 2) * (j * kUnit))
  | none => false

def delL6674 (pChar : Option ℕ) (i j : ℕ) : Bool :=
  let ll := j * kUnit
  let ee := (j + 1) * kUnit
  let dk := dkN i
  let okV := (dk + epsU ≤ ll) || (4 * dk + epsU ≤ lDen + ll) ||
    (match pChar with
     | some p => decide (3 ≤ p ∧ p * dk + epsU ≤ lDen + (p - 2) * ll)
     | none => false)
  decide (ee ≤ e45U ∧ dk + 2 * ee + epsU ≤ lDen) && okV

def delDYp (pChar : Option ℕ) (i j : ℕ) : Bool :=
  decide ((j + 1) * kUnit ≤ dYpN pChar i)

def rectDeletedNat (pChar : Option ℕ) (i j : ℕ) : Bool :=
  delRule4 i j || delOddBand i j || delRowMult pChar i j ||
  delL6674 pChar i j || delDYp pChar i j

/-- Generalized `L6674` physical safety predicate (`lem:row-tworows-half` `L6211` + `Rule 3`). -/
def l6674SafeQ (pChar : Option ℕ) (i j : ℕ) : Prop :=
  let eps : ℚ := 1 / 10000
  let a : ℚ := (i : ℚ) / 1000
  let l : ℚ := (j : ℚ) / 1000
  let e : ℚ := ((j + 1 : ℚ) / 1000)
  let dk : ℚ := dkQ i
  e ≤ 45 / 100 - eps ∧
  1 / 4 < dk ∧
  1 - 2 * dk ≤ a - eps ∧
  dk + 2 * e ≤ 1 - eps ∧
  (dk + eps ≤ l ∨ 4 * dk ≤ 1 + l - eps ∨
    match pChar with
    | some p => 3 ≤ p ∧ (p : ℚ) * dk ≤ 1 + ((p : ℚ) - 2) * l - eps
    | none => False)

/-- Exact §19.3 rectangle contribution (diagonal `i = j` gets half-weight `1/2`, `L6516-6517`). -/
def rectTermQ (pChar : Option ℕ) (cNum i j : ℕ) : ℚ :=
  if rectDeletedNat pChar i j then 0
  else
    let a : ℚ := (i : ℚ) / 1000
    let b : ℚ := ((i + 1 : ℚ) / 1000)
    let l : ℚ := (j : ℚ) / 1000
    let e : ℚ := ((j + 1 : ℚ) / 1000)
    let wt : ℚ := if i = j then 1 / 2 else 1
    wt * JQ cNum a b * JQ cNum l e *
      DQ a (dXpQ pChar i j) * DQ (1 - b) (dXpQ pChar i j) * DQ l (dYpQ pChar i) *
      2 / R1Q pChar i j

/-- Exact `ℕ` numerator/denominator for `rectTermQ` (`om = 71/125`). -/
def rectNum (pChar : Option ℕ) (cNum i j : ℕ) : ℕ :=
  let au := i * kUnit
  let oneMinusB := lDen - (i + 1) * kUnit
  let ll := j * kUnit
  let dx := dXpN pChar i j
  let dy := dYpN pChar i
  jN cNum i * jN cNum j *
    max (omDen * dx) (omNum * au) *
    max (omDen * dx) (omNum * oneMinusB) *
    max (omDen * dy) (omNum * ll)

def rectDen (pChar : Option ℕ) (i j : ℕ) : ℕ :=
  let wtDen := if i = j then 4 else 2
  let au := i * kUnit
  let oneMinusB := lDen - (i + 1) * kUnit
  let ll := j * kUnit
  let dx := dXpN pChar i j
  let dy := dYpN pChar i
  wtDen * (omDen ^ 3) * au * dx * oneMinusB * dx * ll * dy * R1N pChar i j

def checkSafeNat (pChar : Option ℕ) (i j : ℕ) : Bool :=
  let bu := (i + 1) * kUnit
  let ll := j * kUnit
  let ee := (j + 1) * kUnit
  let dy := dYpN pChar i
  let r1 := R1N pChar i j
  let dx := dXpN pChar i j
  decide (240 ≤ j ∧ j ≤ i ∧ i ≤ 495 ∧
    0 < dy ∧ 0 < r1 ∧ 2 * r1 < 4 * dy ∧ 0 < dx ∧
    2 * ee + 2 * r1 + 2 + epsU ≤ lDen ∧
    dx + epsU ≤ ll ∧ dx + 2 * ee + 2 * r1 + epsU < lDen ∧
    dy + 2 * bu < lDen)

def checkRetEntry (pChar : Option ℕ) (cNum : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (i, j, u) := t
  checkSafeNat pChar i j &&
  decide (rectNum pChar cNum i j * mmScale ≤ u * rectDen pChar i j)

def checkRetEntries (pChar : Option ℕ) (cNum : ℕ) (xs : List (ℕ × ℕ × ℕ)) : Bool :=
  xs.all (checkRetEntry pChar cNum)

def sumU (xs : List (ℕ × ℕ × ℕ)) : ℕ :=
  xs.foldl (fun acc t => acc + t.2.2) 0

def delL6674Interval (pChar : Option ℕ) (i j0 j1 : ℕ) : Bool :=
  let ll0 := j0 * kUnit
  let ee1 := (j1 + 1) * kUnit
  let dk := dkN i
  let okV := (dk + epsU ≤ ll0) || (4 * dk + epsU ≤ lDen + ll0) ||
    (match pChar with
     | some p => decide (3 ≤ p ∧ p * dk + epsU ≤ lDen + (p - 2) * ll0)
     | none => false)
  decide (ee1 ≤ e45U ∧ dk + 2 * ee1 + epsU ≤ lDen) && okV

def checkDelInterval (pChar : Option ℕ) (i j0 j1 : ℕ) : Bool :=
  decide (j0 ≤ j1) &&
  (delRule4 i j0 || delOddBand i j0 || delRowMult pChar i j0 ||
   delL6674Interval pChar i j0 j1 || delDYp pChar i j1)

/-- Compact row certificate block: either a deleted interval `[cur, j1]` or consecutive retained `u`s. -/
inductive RowBlock where
  | del (j1 : ℕ)
  | rets (us : List ℕ)

def checkRetsFrom (pChar : Option ℕ) (cNum i : ℕ) : ℕ → List ℕ → ℕ → Option (ℕ × ℕ)
  | cur, [], acc => some (cur, acc)
  | cur, u :: us, acc =>
    if checkRetEntry pChar cNum (i, cur, u) then
      checkRetsFrom pChar cNum i (cur + 1) us (acc + u)
    else none

def checkRowBlocks (pChar : Option ℕ) (cNum i : ℕ) : ℕ → List RowBlock → ℕ → Option (ℕ × ℕ)
  | cur, [], acc => some (cur, acc)
  | cur, RowBlock.del j1 :: rest, acc =>
    if checkDelInterval pChar i cur j1 then
      checkRowBlocks pChar cNum i (j1 + 1) rest acc
    else none
  | cur, RowBlock.rets us :: rest, acc =>
    match checkRetsFrom pChar cNum i cur us acc with
    | some (cur', acc') => checkRowBlocks pChar cNum i cur' rest acc'
    | none => none

/-- Full row certificate check covering all `j ∈ [240, i]`. -/
def checkRowCert (pChar : Option ℕ) (cNum i rowU : ℕ) (blocks : List RowBlock) : Bool :=
  match checkRowBlocks pChar cNum i 240 blocks 0 with
  | some (endJ, acc) => decide (endJ = i + 1 ∧ acc = rowU)
  | none => false

/-- Check a batch of consecutive rows `i ∈ [lo, lo + rows.length - 1]`. -/
def checkRowsFrom (pChar : Option ℕ) (cNum : ℕ) : ℕ → List (ℕ × List RowBlock) → ℕ → Option (ℕ × ℕ)
  | cur, [], acc => some (cur, acc)
  | cur, (rowU, blocks) :: rest, acc =>
    if checkRowCert pChar cNum cur rowU blocks then
      checkRowsFrom pChar cNum (cur + 1) rest (acc + rowU)
    else none

def checkChunk (pChar : Option ℕ) (cNum lo hi chunkU : ℕ) (rows : List (ℕ × List RowBlock)) : Bool :=
  match checkRowsFrom pChar cNum lo rows 0 with
  | some (endI, acc) => decide (endI = hi + 1 ∧ acc = chunkU)
  | none => false

def rowSumQ (pChar : Option ℕ) (cNum i : ℕ) : ℚ :=
  ((Finset.Icc 240 i).sum fun j => rectTermQ pChar cNum i j)

def rangeSumQ (pChar : Option ℕ) (cNum lo hi : ℕ) : ℚ :=
  ((Finset.Icc lo hi).sum fun i => rowSumQ pChar cNum i)

def midSumQ (pChar : Option ℕ) (cNum : ℕ) : ℚ := rangeSumQ pChar cNum 240 495

/-- Exact safety predicate on a retained rectangle (`240 ≤ j ≤ i ≤ 495`). -/
def rectSafeQ (pChar : Option ℕ) (i j : ℕ) : Prop :=
  let b : ℚ := ((i + 1 : ℚ) / 1000)
  let l : ℚ := (j : ℚ) / 1000
  let e : ℚ := ((j + 1 : ℚ) / 1000)
  let dy := dYpQ pChar i
  let r1 := R1Q pChar i j
  let dx := dXpQ pChar i j
  0 < dy ∧ 0 < r1 ∧ r1 / 2 < dy ∧ 0 < dx ∧
  e + r1 < 1 / 2 ∧ dx < l ∧ dx + 2 * (e + r1) < 1 ∧ dy + 2 * b < 1

end ChenPosV2
