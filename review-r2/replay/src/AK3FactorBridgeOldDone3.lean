import AK3FactorBridgeArchiveReplay
import AK3FactorBridgeReverseDone
import AK3FactorBridgeOld3_00
import AK3FactorBridgeOld3_01
import AK3FactorBridgeOld3_02
import AK3FactorBridgeOld3_03
import AK3FactorBridgeOld3_04
import AK3FactorBridgeOld3_05
import AK3FactorBridgeOld3_06
import AK3FactorBridgeOld3_07
import AK3FactorBridgeOld3_08
import AK3FactorBridgeOld3_09
import AK3FactorBridgeOld3_10

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_checked_3 : ∀ i < (oldCode 3).1.length, testOld 3 i = true := by
  intro i hi
  have sz : (oldCode 3).1.length = 711 := by decide +kernel
  rw [sz] at hi
  let j := i / 70
  have hlo : 70*j ≤ i := by dsimp [j]; omega
  have hhi : i < 70*j+70 := by dsimp [j]; omega
  have hj : j < 11 := by omega
  have ok : flatGateSlice 3 j = true := by
    interval_cases j
    · exact old_ok_3_0
    · exact old_ok_3_1
    · exact old_ok_3_2
    · exact old_ok_3_3
    · exact old_ok_3_4
    · exact old_ok_3_5
    · exact old_ok_3_6
    · exact old_ok_3_7
    · exact old_ok_3_8
    · exact old_ok_3_9
    · exact old_ok_3_10
  rw [flat_test_eq 3 i (by decide)]
  exact flat_slice_sound ok hlo hhi

theorem old_match_3 : oldIds 3 = archivedRoots 3 :=
  old_terms_replay every_reverse 3 (by decide +kernel) old_checked_3
end AK3.FactorBridge
