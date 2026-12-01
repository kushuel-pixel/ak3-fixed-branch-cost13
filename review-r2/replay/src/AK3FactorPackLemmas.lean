import AK3FactorWitnessEval
import AK3FactorPackedData
import Mathlib.Data.Nat.Size

namespace AK3.FactorWitness
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

def slot (s i : Nat) := (s >>> (6*i)) % 64
def addSlot (s i x : Nat) := s + (x <<< (6*i))
theorem pow64_eq (i : Nat) : 2^(6*i) = 64^i := by
  rw [pow_mul]; rfl
theorem slot_div (s i : Nat) : slot s i = (s / (64^i)) % 64 := by
  simp [slot,Nat.shiftRight_eq_div_pow,pow64_eq]
theorem addSlot_mul (s i x : Nat) : addSlot s i x = s + x * 64^i := by
  simp [addSlot,Nat.shiftLeft_eq_mul_pow,pow64_eq]
theorem addSlot_bound (s i x : Nat) (hs : s < 64^i) (hx : x<64) :
    addSlot s i x < 64^(i+1) := by
  rw [addSlot_mul,pow_succ]
  have h : x+1 ≤ 64 := by omega
  calc
    s+x*64^i < (x+1)*64^i := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ 64^i*64 := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (64^i) h

theorem slot_at (s i x : Nat) (hs : s<64^i) (hx : x<64) :
    slot (addSlot s i x) i = x := by
  rw [slot_div,addSlot_mul,Nat.add_mul_div_right]
  · rw [Nat.div_eq_of_lt hs,zero_add,Nat.mod_eq_of_lt hx]
  · positivity

theorem slot_before (s i x j : Nat) (hj : j < i) :
    slot (addSlot s i x) j = slot s j := by
  obtain ⟨d,hd⟩ : ∃ d, i=j+1+d := ⟨i-j-1,by omega⟩
  subst i
  rw [slot_div,slot_div,addSlot_mul,pow_add,pow_succ]
  have h : x * (64^j * 64 * 64^d) = (x*64^d*64)*64^j := by ring
  rw [h,Nat.add_mul_div_right]
  · simp
  · positivity

theorem slot_above (s i j : Nat) (hs : s<64^i) (hj : i≤j) : slot s j = 0 := by
  have hh : 64^i ≤ 64^j := Nat.pow_le_pow_right (by decide) hj
  rw [slot_div,Nat.div_eq_of_lt (lt_of_lt_of_le hs hh)]
end AK3.FactorWitness
