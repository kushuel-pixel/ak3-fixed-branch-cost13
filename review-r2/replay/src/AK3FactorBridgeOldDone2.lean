import AK3FactorBridgeArchiveReplay
import AK3FactorBridgeReverseDone
import AK3FactorBridgeOld2_00
import AK3FactorBridgeOld2_01
import AK3FactorBridgeOld2_02
import AK3FactorBridgeOld2_03
import AK3FactorBridgeOld2_04
import AK3FactorBridgeOld2_05
import AK3FactorBridgeOld2_06
import AK3FactorBridgeOld2_07
import AK3FactorBridgeOld2_08
import AK3FactorBridgeOld2_09
import AK3FactorBridgeOld2_10

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_checked_2 : ∀ i < (oldCode 2).1.length, testOld 2 i = true := by
  intro i hi
  have sz : (oldCode 2).1.length = 728 := by decide +kernel
  rw [sz] at hi
  let j := i / 70
  have hlo : 70*j ≤ i := by dsimp [j]; omega
  have hhi : i < 70*j+70 := by dsimp [j]; omega
  have hj : j < 11 := by omega
  have ok : flatGateSlice 2 j = true := by
    interval_cases j
    · exact old_ok_2_0
    · exact old_ok_2_1
    · exact old_ok_2_2
    · exact old_ok_2_3
    · exact old_ok_2_4
    · exact old_ok_2_5
    · exact old_ok_2_6
    · exact old_ok_2_7
    · exact old_ok_2_8
    · exact old_ok_2_9
    · exact old_ok_2_10
  rw [flat_test_eq 2 i (by decide)]
  exact flat_slice_sound ok hlo hhi

theorem old_match_2 : oldIds 2 = archivedRoots 2 :=
  old_terms_replay every_reverse 2 (by decide +kernel) old_checked_2
end AK3.FactorBridge
