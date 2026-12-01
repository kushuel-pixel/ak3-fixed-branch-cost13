import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 27000
set_option maxHeartbeats 8000000
def secondMask (s : Nat) : Nat := digit (M1.flags[s/50]?.getD 0) 6 (s%50)

def maskSlice (j : Nat) : Bool :=
  (List.range' (60*j) 60).all (fun s => secondMask s == 0 || secondMask s == 18)

private theorem mask_slices (j : Nat) (hj : j < 12) : maskSlice j = true := by
  interval_cases j <;> decide +kernel

theorem mask_cases (s : Nat) (hs : s < M1.size) : secondMask s = 0 ∨ secondMask s = 18 := by
  change s < 720 at hs
  have hb : s/60 < 12 := by omega
  have hm : s ∈ List.range' (60*(s/60)) 60 := by rw [List.mem_range']; exact ⟨s%60,by omega,by omega⟩
  have h := List.all_eq_true.mp (mask_slices (s/60) hb) s hm
  simpa only [Bool.or_eq_true,beq_iff_eq] using h

theorem output_eq_mask (s r : Nat) : output M1 s r = (secondMask s).testBit r := rfl
#print axioms mask_cases
end AK3.FactorLower.Shortlist
