import AK3FactorLowerSplit
import AK3FactorLowerAssignmentsData

namespace AK3.FactorLower
open AK3.FactorWitness
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def rowCheck : Nat × Nat × Nat → Bool
  | (a,b,c) => b == 0 || (a == 0 && c == 0)

theorem active_rows_check : activeRows.all rowCheck = true := by decide +kernel

private theorem powers30 : ∀ z : Code, twoPower z 30 = code 0 := by
  intro z
  fin_cases z <;> decide +kernel

def rowAssignment (t : Nat × Nat × Nat) : Letter → Perm5
  | .first => decode (code t.1)
  | .middle => decode (code t.2.1)
  | .last => decode (code t.2.2)

theorem active_row_split (t : Nat × Nat × Nat) (ht : t ∈ activeRows) :
    splitAssignment (rowAssignment t) := by
  have h := List.all_eq_true.mp active_rows_check t ht
  rcases t with ⟨a,b,c⟩
  simp [rowCheck] at h
  have h0 : decode (code 0) = 1 := decode_one
  rcases h with rfl|⟨rfl,rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h0,h0⟩

theorem active_row_read (t : Nat × Nat × Nat) (ht : t ∈ activeRows) (w : List Signed) :
    readLetters (rowAssignment t) w =
      if rowAssignment t .middle = 1 then readLetters (rowAssignment t) (skeleton w)
      else rowAssignment t .middle ^ (middleSum w % 30) := by
  apply read_split _ _ (active_row_split t ht)
  change (decode (code t.2.1)) ^ (30 : ℤ) = 1
  change (decode (code t.2.1)) ^ ((30 : ℕ) : ℤ) = 1
  rw [zpow_natCast, ← decode_twoPower, powers30]
  exact decode_one

#print axioms active_rows_check
#print axioms active_row_read
end AK3.FactorLower
