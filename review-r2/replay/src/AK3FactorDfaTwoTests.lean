import AK3FactorDfaSecondMask
import AK3FactorDfaParity
import AK3FactorDfaSecondDone
import AK3FactorDfaCandidates

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

private theorem bit18 (k : Fin 6) : (18 : Nat).testBit k.val = true ↔ k.val = 1 ∨ k.val = 4 := by
  fin_cases k <;> decide +kernel

private theorem mask_even (r mask : Nat) (he : r%2 = 0) (hm : mask = 0 ∨ mask = 18)
    (hb : mask.testBit (r%6) = true) : r%6 = 4 ∧ mask.testBit 4 = true := by
  rcases hm with rfl|rfl
  · simp at hb
  · have h := (bit18 ⟨r%6,Nat.mod_lt _ (by decide)⟩).mp hb
    change r%6 = 1 ∨ r%6 = 4 at h
    exact ⟨by omega, by decide⟩

private theorem both_bits (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem two_tests_characterization (w : List Int) (hw : Reduced w) (r : Nat) :
    (first w r = true ∧ second w r = true) ↔
    r % 6 = 4 ∧ acceptedAt (runMachine M0 w) (runMachine M1 w) = true := by
  have ha := reduced_alphabet w hw
  let s := runMachine M0 w
  let t := runMachine M1 w
  have ht := (run_correct M1 gates1 roots1 links1 seed1 (cert1 all_slices1) w ha).1
  have h0 : first w r = output M0 s (r%2) := first_dfa_exact w ha r
  have h1 : second w r = (secondMask t).testBit (r%6) :=
    (second_dfa_exact w ha r).trans (output_eq_mask t (r%6))
  have ht4 : output M1 t 4 = (secondMask t).testBit 4 := output_eq_mask t 4
  constructor
  · intro hp
    have he : r%2 = 0 := by
      by_contra hn
      have hu : r%2 = 1 := by omega
      have reject := first_rejects_odd_or_odd_residue w ha r (Or.inr hu)
      exact Bool.false_ne_true (reject.symm.trans hp.1)
    have left : output M0 s 0 = true :=
      (congrArg (output M0 s) he.symm).trans (h0.symm.trans hp.1)
    have ⟨hr,right⟩ := mask_even r (secondMask t) he (mask_cases t ht) (h1.symm.trans hp.2)
    exact ⟨hr,(both_bits _ _).mpr ⟨left,ht4.trans right⟩⟩
  · rintro ⟨hr,hh⟩
    change (output M0 s 0 && output M1 t 4) = true at hh
    have hp := (both_bits _ _).mp hh
    have he : r%2 = 0 := by omega
    exact ⟨h0.trans ((congrArg (output M0 s) he).trans hp.1),
      h1.trans ((congrArg (fun k => (secondMask t).testBit k) hr).trans (ht4.symm.trans hp.2))⟩

#print axioms two_tests_characterization
end AK3.FactorLower.Shortlist
