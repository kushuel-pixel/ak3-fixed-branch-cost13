import AK3FactorLowerAssignments
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower
private theorem powers30 : ∀ a : Code, twoPower a 30 = code 0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem perm_power30 (a : Code) : decode a ^ (30 : ℤ) = 1 := by
  rw [show (30 : ℤ) = ((30 : ℕ) : ℤ) from rfl,zpow_natCast,← decode_twoPower,powers30]
  exact decode_one
end AK3.FactorBridge
