import AK3FactorBridgeArchiveReplay
import AK3FactorBridgeReverseDone
import AK3FactorBridgeOld0_00
import AK3FactorBridgeOld0_01
import AK3FactorBridgeOld0_02

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_checked_0 : ∀ i < (oldCode 0).1.length, testOld 0 i = true := by
  intro i hi
  have sz : (oldCode 0).1.length = 154 := by decide +kernel
  rw [sz] at hi
  let j := i / 70
  have hlo : 70*j ≤ i := by dsimp [j]; omega
  have hhi : i < 70*j+70 := by dsimp [j]; omega
  have hj : j < 3 := by omega
  have ok : flatGateSlice 0 j = true := by
    interval_cases j
    · exact old_ok_0_0
    · exact old_ok_0_1
    · exact old_ok_0_2
  rw [flat_test_eq 0 i (by decide)]
  exact flat_slice_sound ok hlo hhi

theorem old_match_0 : oldIds 0 = archivedRoots 0 :=
  old_terms_replay every_reverse 0 (by decide +kernel) old_checked_0
end AK3.FactorBridge
