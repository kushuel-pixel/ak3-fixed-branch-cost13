import AK3FactorBridgeArchiveReplay
import AK3FactorBridgeReverseDone
import AK3FactorBridgeOld1_00
import AK3FactorBridgeOld1_01
import AK3FactorBridgeOld1_02
import AK3FactorBridgeOld1_03
import AK3FactorBridgeOld1_04
import AK3FactorBridgeOld1_05
import AK3FactorBridgeOld1_06

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_checked_1 : ∀ i < (oldCode 1).1.length, testOld 1 i = true := by
  intro i hi
  have sz : (oldCode 1).1.length = 432 := by decide +kernel
  rw [sz] at hi
  let j := i / 70
  have hlo : 70*j ≤ i := by dsimp [j]; omega
  have hhi : i < 70*j+70 := by dsimp [j]; omega
  have hj : j < 7 := by omega
  have ok : flatGateSlice 1 j = true := by
    interval_cases j
    · exact old_ok_1_0
    · exact old_ok_1_1
    · exact old_ok_1_2
    · exact old_ok_1_3
    · exact old_ok_1_4
    · exact old_ok_1_5
    · exact old_ok_1_6
  rw [flat_test_eq 1 i (by decide)]
  exact flat_slice_sound ok hlo hhi

theorem old_match_1 : oldIds 1 = archivedRoots 1 :=
  old_terms_replay every_reverse 1 (by decide +kernel) old_checked_1
end AK3.FactorBridge
