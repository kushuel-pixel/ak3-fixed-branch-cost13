import AK3FactorBridgeAllPass
namespace AK3.FactorBridge
open AK3.FactorLower AK3.FactorLower.Shortlist AK3.LabelReplay.Grounding
noncomputable section

theorem original_raw_passes (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    RawPasses (reducedInput w) (inputResidue w) := by
  let x := reducedInput w
  let r := inputResidue w
  have h0 : first x r.val = true := original_passes_first j d w sol
  have h1 : second x r.val = true := original_passes_plan j d w sol 1 (by decide)
  have h2 : third x r.val = true := original_passes_plan j d w sol 2 (by decide)
  have h3 : fourth x r.val = true := original_passes_plan j d w sol 3 (by decide)
  have h4 : fifth x r.val = true := original_passes_plan j d w sol 4 (by decide)
  exact ⟨(first_eq_full x r).symm.trans h0,(second_eq_full x r).symm.trans h1,h2,h3,h4⟩

/-- Cost 11 or less is impossible for the supported conjugator family.
    The cost counts only occurrences of generators 1 and 6, including inverses. -/
theorem no_original_solution_budget_eleven (j : ℤ) (d : B) (w : List Signed)
    (budget : (skeleton w).length ≤ 11) :
    compareZ j d ≠ target (liftedInput w) := by
  intro sol
  exact short_solution_not_raw_passes j d w sol budget (original_raw_passes j d w sol)

/-- The bound also holds for the freely reduced 1/6 projection, not just the
    unreduced count of letters in the given representative. -/
theorem original_requires_reduced_cost_twelve (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    12 ≤ (reducedInput w).length := by
  by_contra hh
  have len : (reducedInput w).length ≤ 11 := by omega
  have h := no_short_return_in_six_plans_kernel
    (reducedInput w) (inputResidue w) len (reducedInput_reduced w)
    (original_raw_passes j d w sol) (actualLow d sixthStart)
  exact h (original_returns_in_sixth j d w sol)

#print axioms original_requires_reduced_cost_twelve
#print axioms original_raw_passes
#print axioms no_original_solution_budget_eleven
end
end AK3.FactorBridge
