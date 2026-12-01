import AK3FactorThirdFinalJoin
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 500000
theorem only_one_raw_candidate_kernel (w : List Int) (r : Fin 30)
    (len : w.length ≤ 11) (red : Reduced w) :
    RawPasses w r ↔ w = survivingSkeleton ∧ r.val = 4 := by
  constructor
  · intro hp
    have h : Passes w r.val := ⟨r.isLt, (first_eq_full w r).trans hp.1,
      (second_eq_full w r).trans hp.2.1, hp.2.2⟩
    have hc := third_kernel_cover w r.val red len r.isLt h.2.1 h.2.2.1 h.2.2.2.1
    have ht : (fourth w r.val && fifth w r.val) = true := by
      rw [Bool.and_eq_true]
      exact h.2.2.2.2
    exact Prod.mk.inj (linked_tail_only (w,r.val) hc ht)
  · rintro ⟨hw,hr⟩
    have eq : r = ⟨4,by decide⟩ := Fin.ext hr
    rw [hw,eq]
    unfold RawPasses
    decide +kernel

theorem no_short_return_in_six_plans_kernel (w : List Int) (r : Fin 30)
    (len : w.length ≤ 11) (red : Reduced w) (h : RawPasses w r)
    (x : AK3.FactorWitness.Perm5) : ¬ Returns (actualPairs w r.val) x x := by
  obtain ⟨hw,hr⟩ := (only_one_raw_candidate_kernel w r len red).mp h
  rw [hw,hr]
  exact no_group_return_plan_six x

#print axioms only_one_raw_candidate_kernel
#print axioms no_short_return_in_six_plans_kernel
end AK3.FactorLower.Shortlist

