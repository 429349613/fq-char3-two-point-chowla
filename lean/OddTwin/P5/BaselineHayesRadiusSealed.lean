module

public import OddTwin.Core.PrimeJetRangeLower
import OddTwin.Core.HayesWeilRHAll

public section

open Polynomial
open OddTwin.PrimeJetRangeLower

namespace OddTwin.P5.BaselineHayes

set_option warningAsError true

/-- Unrestricted divided-ray radius with only the statement's ray API
publicly imported. The full moment proof is used privately. -/
theorem radius_sealed {F : Type*} [Field F] [Fintype F]
    {I : F[X]} (hI : I.Monic) (j : ℕ) :
    RayRadius I j (Real.sqrt (Fintype.card F : ℝ)) :=
  (OddTwin.HayesWeilRHAll.classicalHayesWeilRH_all F).rayRadius_sqrt I hI j

#print axioms radius_sealed

end OddTwin.P5.BaselineHayes
