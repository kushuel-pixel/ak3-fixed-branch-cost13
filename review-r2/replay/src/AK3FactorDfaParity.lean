import AK3FactorDfaFirstDone
import AK3FactorDfaParityData

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0

def stateOdd (s : Nat) : Bool := firstParityBits.testBit s

def parityRow (s : Nat) : Bool :=
  (List.range 4).all (fun c => stateOdd (edge M0 s c) == !stateOdd s) &&
    ((!stateOdd s || !output M0 s 0) && !output M0 s 1)

def paritySlice (j : Nat) : Bool := (List.range' (25*j) 25).all parityRow

private theorem all_parity_slices (j : Nat) (h : j < 12) : paritySlice j = true := by
  interval_cases j <;> decide +kernel

private theorem parity_cert (s : Nat) (hs : s < M0.size) : parityRow s = true := by
  change s < 300 at hs
  have hb : s/25 < 12 := by omega
  have hm : s ∈ List.range' (25*(s/25)) 25 := by rw [List.mem_range']; exact ⟨s%25,by omega,by omega⟩
  exact List.all_eq_true.mp (all_parity_slices (s/25) hb) s hm

theorem runMachine_odd (w : List Int) (hw : inAlphabet w) :
    stateOdd (runMachine M0 w) = (w.length % 2 == 1) := by
  induction w with
  | nil => decide +kernel
  | cons a w ih =>
    have ha := letter_index a (hw a List.mem_cons_self)
    have htail : inAlphabet w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hbound := (run_correct M0 gates0 roots0 links0 seed0 (cert0 all_slices0) w htail).1
    have hr := parity_cert (runMachine M0 w) hbound
    simp only [parityRow,Bool.and_eq_true] at hr
    have ht := beq_iff_eq.mp (List.all_eq_true.mp hr.1 _ (List.mem_range.mpr ha.1))
    change stateOdd (edge M0 (runMachine M0 w) (alphabet.idxOf a)) = ((a::w).length % 2 == 1)
    rw [ht,ih htail]
    simp only [List.length_cons]
    by_cases hl : w.length % 2 = 1
    · have h' : (w.length + 1) % 2 = 0 := by omega
      simp [hl,h']
    · have h' : (w.length + 1) % 2 = 1 := by omega
      simp [hl,h']

theorem first_rejects_odd_or_odd_residue (w : List Int) (hw : inAlphabet w) (r : Nat)
    (h : w.length % 2 = 1 ∨ r % 2 = 1) : first w r = false := by
  rw [first_dfa_exact w hw r]
  let s := runMachine M0 w
  have hb := (run_correct M0 gates0 roots0 links0 seed0 (cert0 all_slices0) w hw).1
  have hr := parity_cert s hb
  simp only [parityRow,Bool.and_eq_true,Bool.not_eq_true'] at hr
  by_cases hd : r % 2 = 1
  · rw [hd]
    exact hr.2.2
  · have hz : r % 2 = 0 := by omega
    have hl : w.length % 2 = 1 := h.resolve_right hd
    have ho : stateOdd s = true := by
      simpa [s,hl] using runMachine_odd w hw
    rw [hz]
    simpa [ho] using hr.2.1

theorem reduced_alphabet (w : List Int) (hr : Reduced w) : inAlphabet w := by
  induction w with
  | nil => simp [inAlphabet]
  | cons a w ih =>
    intro b hb
    rcases List.mem_cons.mp hb with h | h
    · simpa [h] using hr.1
    · exact ih hr.2.2 b h

theorem passes_even (w : List Int) (hw : Reduced w) (r : Nat) (hp : Passes w r) :
    w.length % 2 = 0 ∧ r % 2 = 0 := by
  have hh : ¬ (w.length % 2 = 1 ∨ r % 2 = 1) := by
    intro h
    have hf := first_rejects_odd_or_odd_residue w (reduced_alphabet w hw) r h
    rw [hp.2.1] at hf
    contradiction
  omega

#print axioms passes_even
#print axioms runMachine_odd
#print axioms first_rejects_odd_or_odd_residue
end AK3.FactorLower.Shortlist
