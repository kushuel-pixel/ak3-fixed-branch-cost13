import AK3FactorBridgeArchiveReplay
import AK3FactorBridgeReverseDone
import AK3FactorBridgeOld5_00
import AK3FactorBridgeOld5_01
import AK3FactorBridgeOld5_02
import AK3FactorBridgeOld5_03
import AK3FactorBridgeOld5_04
import AK3FactorBridgeOld5_05
import AK3FactorBridgeOld5_06
import AK3FactorBridgeOld5_07
import AK3FactorBridgeOld5_08
import AK3FactorBridgeOld5_09
import AK3FactorBridgeOld5_10
import AK3FactorBridgeOld5_11

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_checked_5 : ∀ i < (oldCode 5).1.length, testOld 5 i = true := by
  intro i hi
  have sz : (oldCode 5).1.length = 836 := by decide +kernel
  rw [sz] at hi
  let j := i / 70
  have hlo : 70*j ≤ i := by dsimp [j]; omega
  have hhi : i < 70*j+70 := by dsimp [j]; omega
  have hj : j < 12 := by omega
  have ok : flatGateSlice 5 j = true := by
    interval_cases j
    · exact old_ok_5_0
    · exact old_ok_5_1
    · exact old_ok_5_2
    · exact old_ok_5_3
    · exact old_ok_5_4
    · exact old_ok_5_5
    · exact old_ok_5_6
    · exact old_ok_5_7
    · exact old_ok_5_8
    · exact old_ok_5_9
    · exact old_ok_5_10
    · exact old_ok_5_11
  rw [flat_test_eq 5 i (by decide)]
  exact flat_slice_sound ok hlo hhi

theorem old_match_5 : oldIds 5 = archivedRoots 5 :=
  old_terms_replay every_reverse 5 (by decide +kernel) old_checked_5
end AK3.FactorBridge
