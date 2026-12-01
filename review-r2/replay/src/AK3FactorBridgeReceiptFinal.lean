import AK3FactorBridgeReceiptAssemble
import AK3FactorBridgeReverseDone
import AK3FactorBridgeIdMilestone
import AK3FactorBridgePiece2_00
import AK3FactorBridgePiece2_01
import AK3FactorBridgePiece2_02
import AK3FactorBridgePiece2_03
import AK3FactorBridgePiece2_04
import AK3FactorBridgePiece2_05
import AK3FactorBridgePiece2_06
import AK3FactorBridgePiece2_07
import AK3FactorBridgePiece2_08
import AK3FactorBridgePiece2_09
import AK3FactorBridgePiece2_10
import AK3FactorBridgePiece2_11
import AK3FactorBridgePiece2_12
import AK3FactorBridgePiece2_13
import AK3FactorBridgePiece2_14
import AK3FactorBridgePiece2_15
import AK3FactorBridgePiece2_16
import AK3FactorBridgePiece2_17
import AK3FactorBridgePiece3_00
import AK3FactorBridgePiece3_01
import AK3FactorBridgePiece3_02
import AK3FactorBridgePiece3_03
import AK3FactorBridgePiece3_04
import AK3FactorBridgePiece3_05
import AK3FactorBridgePiece3_06
import AK3FactorBridgePiece3_07
import AK3FactorBridgePiece3_08
import AK3FactorBridgePiece3_09
import AK3FactorBridgePiece3_10
import AK3FactorBridgePiece3_11
import AK3FactorBridgePiece3_12
import AK3FactorBridgePiece3_13
import AK3FactorBridgePiece3_14
import AK3FactorBridgePiece3_15
import AK3FactorBridgePiece3_16
import AK3FactorBridgePiece3_17
import AK3FactorBridgePiece4_00
import AK3FactorBridgePiece4_01
import AK3FactorBridgePiece4_02
import AK3FactorBridgePiece4_03
import AK3FactorBridgePiece4_04
import AK3FactorBridgePiece4_05
import AK3FactorBridgePiece4_06
import AK3FactorBridgePiece4_07
import AK3FactorBridgePiece4_08
import AK3FactorBridgePiece4_09
import AK3FactorBridgePiece4_10
import AK3FactorBridgePiece4_11
import AK3FactorBridgePiece4_12
import AK3FactorBridgePiece4_13
import AK3FactorBridgePiece4_14
import AK3FactorBridgePiece4_15
import AK3FactorBridgePiece4_16
import AK3FactorBridgePiece4_17
import AK3FactorBridgePiece5_00
import AK3FactorBridgePiece5_01
import AK3FactorBridgePiece5_02
import AK3FactorBridgePiece5_03
import AK3FactorBridgePiece5_04
import AK3FactorBridgePiece5_05
import AK3FactorBridgePiece5_06
import AK3FactorBridgePiece5_07
import AK3FactorBridgePiece5_08
import AK3FactorBridgePiece5_09
import AK3FactorBridgePiece5_10
import AK3FactorBridgePiece5_11
import AK3FactorBridgePiece5_12
import AK3FactorBridgePiece5_13
import AK3FactorBridgePiece5_14
import AK3FactorBridgePiece5_15
import AK3FactorBridgePiece5_16
import AK3FactorBridgePiece5_17

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 15000000

theorem plan2_receipt_match : newRoots 2 = archivedRoots 2 := by
  apply matching_roots 2 18 (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j
  · exact proof2_00 every_reverse
  · exact proof2_01 every_reverse
  · exact proof2_02 every_reverse
  · exact proof2_03 every_reverse
  · exact proof2_04 every_reverse
  · exact proof2_05 every_reverse
  · exact proof2_06 every_reverse
  · exact proof2_07 every_reverse
  · exact proof2_08 every_reverse
  · exact proof2_09 every_reverse
  · exact proof2_10 every_reverse
  · exact proof2_11 every_reverse
  · exact proof2_12 every_reverse
  · exact proof2_13 every_reverse
  · exact proof2_14 every_reverse
  · exact proof2_15 every_reverse
  · exact proof2_16 every_reverse
  · exact proof2_17 every_reverse
theorem plan3_receipt_match : newRoots 3 = archivedRoots 3 := by
  apply matching_roots 3 18 (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j
  · exact proof3_00 every_reverse
  · exact proof3_01 every_reverse
  · exact proof3_02 every_reverse
  · exact proof3_03 every_reverse
  · exact proof3_04 every_reverse
  · exact proof3_05 every_reverse
  · exact proof3_06 every_reverse
  · exact proof3_07 every_reverse
  · exact proof3_08 every_reverse
  · exact proof3_09 every_reverse
  · exact proof3_10 every_reverse
  · exact proof3_11 every_reverse
  · exact proof3_12 every_reverse
  · exact proof3_13 every_reverse
  · exact proof3_14 every_reverse
  · exact proof3_15 every_reverse
  · exact proof3_16 every_reverse
  · exact proof3_17 every_reverse
theorem plan4_receipt_match : newRoots 4 = archivedRoots 4 := by
  apply matching_roots 4 18 (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j
  · exact proof4_00 every_reverse
  · exact proof4_01 every_reverse
  · exact proof4_02 every_reverse
  · exact proof4_03 every_reverse
  · exact proof4_04 every_reverse
  · exact proof4_05 every_reverse
  · exact proof4_06 every_reverse
  · exact proof4_07 every_reverse
  · exact proof4_08 every_reverse
  · exact proof4_09 every_reverse
  · exact proof4_10 every_reverse
  · exact proof4_11 every_reverse
  · exact proof4_12 every_reverse
  · exact proof4_13 every_reverse
  · exact proof4_14 every_reverse
  · exact proof4_15 every_reverse
  · exact proof4_16 every_reverse
  · exact proof4_17 every_reverse
theorem plan5_receipt_match : newRoots 5 = archivedRoots 5 := by
  apply matching_roots 5 18 (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j
  · exact proof5_00 every_reverse
  · exact proof5_01 every_reverse
  · exact proof5_02 every_reverse
  · exact proof5_03 every_reverse
  · exact proof5_04 every_reverse
  · exact proof5_05 every_reverse
  · exact proof5_06 every_reverse
  · exact proof5_07 every_reverse
  · exact proof5_08 every_reverse
  · exact proof5_09 every_reverse
  · exact proof5_10 every_reverse
  · exact proof5_11 every_reverse
  · exact proof5_12 every_reverse
  · exact proof5_13 every_reverse
  · exact proof5_14 every_reverse
  · exact proof5_15 every_reverse
  · exact proof5_16 every_reverse
  · exact proof5_17 every_reverse

/-- All six checked plans agree in both ordered coefficient registers. -/
theorem all_plan_coefficient_ids (k : Nat) (hk : k < 6) :
    newRoots k = archivedRoots k := by
  interval_cases k
  · exact first_plan_id_match
  · exact second_plan_id_match
  · exact plan2_receipt_match
  · exact plan3_receipt_match
  · exact plan4_receipt_match
  · exact plan5_receipt_match

#print axioms all_plan_coefficient_ids
end AK3.FactorBridge
