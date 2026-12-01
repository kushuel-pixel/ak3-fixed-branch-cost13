import AK3FactorBridgeArchiveReplay
import AK3FactorBridgeReverseDone
import AK3FactorBridgeOld4_00
import AK3FactorBridgeOld4_01
import AK3FactorBridgeOld4_02
import AK3FactorBridgeOld4_03
import AK3FactorBridgeOld4_04
import AK3FactorBridgeOld4_05
import AK3FactorBridgeOld4_06
import AK3FactorBridgeOld4_07
import AK3FactorBridgeOld4_08
import AK3FactorBridgeOld4_09
import AK3FactorBridgeOld4_10

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_checked_4 : ∀ i < (oldCode 4).1.length, testOld 4 i = true := by
  intro i hi
  have sz : (oldCode 4).1.length = 718 := by decide +kernel
  rw [sz] at hi
  let j := i / 70
  have hlo : 70*j ≤ i := by dsimp [j]; omega
  have hhi : i < 70*j+70 := by dsimp [j]; omega
  have hj : j < 11 := by omega
  have ok : flatGateSlice 4 j = true := by
    interval_cases j
    · exact old_ok_4_0
    · exact old_ok_4_1
    · exact old_ok_4_2
    · exact old_ok_4_3
    · exact old_ok_4_4
    · exact old_ok_4_5
    · exact old_ok_4_6
    · exact old_ok_4_7
    · exact old_ok_4_8
    · exact old_ok_4_9
    · exact old_ok_4_10
  rw [flat_test_eq 4 i (by decide)]
  exact flat_slice_sound ok hlo hhi

theorem old_match_4 : oldIds 4 = archivedRoots 4 :=
  old_terms_replay every_reverse 4 (by decide +kernel) old_checked_4
end AK3.FactorBridge
