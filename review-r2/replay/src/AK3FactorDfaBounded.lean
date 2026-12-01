import AK3FactorDfaTwoTests
import AK3FactorDfaCandidateDone

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

/-- Complete cover for the first two checks: 1515 skeletons, and one residue mod 6. -/
theorem first_two_bounded_cover (w : List Int) (hw : Reduced w) (len : w.length ≤ 11)
    (r : Nat) (h0 : first w r = true) (h1 : second w r = true) :
    w ∈ shortCandidates ∧ r % 6 = 4 := by
  have hj : w.length % 2 ≠ 1 := by
    intro ho
    have hr := first_rejects_odd_or_odd_residue w (reduced_alphabet w hw) r (Or.inl ho)
    rw [h0] at hr
    contradiction
  have hlen : w.length ≤ 10 := by omega
  obtain ⟨hr,ha⟩ := (two_tests_characterization w hw r).mp ⟨h0,h1⟩
  exact ⟨accepted_bounded_mem w hw hlen ha,hr⟩

#print axioms first_two_bounded_cover
end AK3.FactorLower.Shortlist
