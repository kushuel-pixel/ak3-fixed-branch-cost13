import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_15 : RowPieces :=
  ⟨⟨3212,3213,[3171, 3172, 3174, 3175, 3176, 3177, 3211, 3194, 3195, 3196, 3212],[582, 583, 3198, 3199, 3213]⟩,⟨3215,3242,[3171, 3172, 3174, 3175, 3176, 3177, 3211, 3215],[3233, 3234, 3235, 3236, 582, 583, 3237, 3238, 3239, 698, 699, 3240, 3241, 3242]⟩,3211,[3171, 3172, 3174, 3175, 3176, 3177, 3211],[3243, 3244, 3245, 3214, 3246, 3247, 3248, 3149, 3249]⟩
theorem pieces5_15_0 : testA (routeAt 5 15).left pieces5_15.left = true := by decide +kernel
theorem pieces5_15_1 : testB (routeAt 5 15).left pieces5_15.left = true := by decide +kernel
theorem pieces5_15_2 : testA (routeAt 5 15).right pieces5_15.right = true := by decide +kernel
theorem pieces5_15_3 : testB (routeAt 5 15).right pieces5_15.right = true := by decide +kernel
theorem pieces5_15_4 : testPre (routeAt 5 15) pieces5_15 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 15 = (3246, 3249) := by
  have hr : AK3.FactorLower.planSixRoots[15]? = some (760, 763) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 15) pieces5_15.left.last pieces5_15.right.last pieces5_15.prefixResult pieces5_15.coreReceipt ==
    some ((3246, 3249),[])) = true := by decide +kernel

theorem pieces5_15_5 : testCoreAt 5 15 pieces5_15 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_15 (rev : ReverseAll) : idRow lowIds (routeAt 5 15) = archivedAt 5 15 :=
  all_pieces_sound rev 5 15 pieces5_15 pieces5_15_0 pieces5_15_1 pieces5_15_2 pieces5_15_3 pieces5_15_4 pieces5_15_5
#print axioms proof5_15
end AK3.FactorBridge
