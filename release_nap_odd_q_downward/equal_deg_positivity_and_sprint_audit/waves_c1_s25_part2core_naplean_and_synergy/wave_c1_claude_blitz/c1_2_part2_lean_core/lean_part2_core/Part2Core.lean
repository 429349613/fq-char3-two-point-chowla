import Part2Core.Box
import Part2Core.Wronskian
import Part2Core.L3810
import Part2Core.L6674
import Part2Core.CartierTheta
import Part2Core.CartierDual
import Part2Core.CartierOp
import Part2Core.HankelBasic
import Part2Core.HankelRec
import Part2Core.HankelCount

/-!
# Part2Core (Author: nap)

Lean 4 formalization of core algebraic and structural lemmas of Part II of
`hexagon:2612.01695v1` (an unreviewed preprint, not an arXiv identifier).  Every statement
was re-derived from first principles; nothing is imported from the preprint.

* `Part2Core.Box`: coefficient boxes `V_ℓ` and coefficient vectors.
* `Part2Core.Wronskian`: Wronskian identities, the two-jet relations and the row pencil.
* `Part2Core.L3810`: the divisor-lift count replacing L3808-3812 (`l3810_card_le`).
* `Part2Core.L6674`: deletion soundness of the odd pattern test (`odd_pattern_test_eq_zero`).
* `Part2Core.CartierTheta`, `Part2Core.CartierDual`, `Part2Core.CartierOp`: the lattices
  `L(c₀)`, integrality and exact duality of `lem:row-car-dual`
  (`mem_cartierLattice_iff_pairing`, `mem_cartierLattice_iff_dvd_cartier`, `cartier_dot`).
* `Part2Core.HankelBasic`, `Part2Core.HankelRec`, `Part2Core.HankelCount`: the Hankel rank
  recursion `lem:odd-rec` (`odd_rec_direct`, `odd_rec_rank_le`, `odd_rec_rank_eq`,
  `odd_rec_kernel`) and the entropy bound `card_hankel_rank_eq_le`.
-/
