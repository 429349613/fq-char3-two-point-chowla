module

public import OddTwin.Certs.QuadraturePWLModel

/-! Exact cost correspondence transfers the ceiling bounds to the model. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature

theorem checked_transcript_sum
    (transcript : List (ℤ × ℤ × ℤ × ℤ)) (rows : List (ℤ × ℤ × ℤ))
    (hf : transcript.map (fun (_,_,n,d) => (n,d)) = rows.map (fun (n,d,_) => (n,d)))
    (hc : rows.all (fun (n,d,w) => ceilingCheck n d w) = true) :
    (transcript.map (fun (_,_,n,d) => (n : ℚ) / (d : ℚ))).sum ≤
      (((rows.map (fun (_,_,w) => w)).sum : ℤ) : ℚ) := by
  have hq := congrArg (List.map (fun (p : ℤ × ℤ) => (p.1 : ℚ) / (p.2 : ℚ))) hf
  simp only [List.map_map] at hq
  have hT : (transcript.map ((fun (p : ℤ × ℤ) => (p.1 : ℚ) / (p.2 : ℚ)) ∘
          (fun (_,_,n,d) => (n,d)))) =
        transcript.map (fun (_,_,n,d) => (n : ℚ) / (d : ℚ)) := by
    congr 1
  have hR : (rows.map ((fun (p : ℤ × ℤ) => (p.1 : ℚ) / (p.2 : ℚ)) ∘
          (fun (n,d,_) => (n,d)))) = rows.map (fun (n,d,_) => (n : ℚ) / (d : ℚ)) := by
    congr 1
  rw [hT,hR] at hq
  rw [hq]
  exact sum_of_checked_ceilings rows hc

end OddTwin.Certs.Quadrature
