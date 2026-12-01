import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_14 : RowPieces :=
  ⟨⟨3167,3170,[3151, 3165, 3166, 3167],[1259, 1260, 3168, 3169, 3170]⟩,⟨3178,3200,[3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178],[3194, 3195, 3196, 3197, 582, 583, 3198, 3199, 3200]⟩,32,[],[3203, 3201, 3202, 3204, 3205, 3206, 3207, 3208, 3209, 3210]⟩
theorem pieces5_14_0 : testA (routeAt 5 14).left pieces5_14.left = true := by decide +kernel
theorem pieces5_14_1 : testB (routeAt 5 14).left pieces5_14.left = true := by decide +kernel
theorem pieces5_14_2 : testA (routeAt 5 14).right pieces5_14.right = true := by decide +kernel
theorem pieces5_14_3 : testB (routeAt 5 14).right pieces5_14.right = true := by decide +kernel
theorem pieces5_14_4 : testPre (routeAt 5 14) pieces5_14 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 14 = (3206, 3210) := by
  have hr : AK3.FactorLower.planSixRoots[14]? = some (718, 722) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 14) pieces5_14.left.last pieces5_14.right.last pieces5_14.prefixResult pieces5_14.coreReceipt ==
    some ((3206, 3210),[])) = true := by decide +kernel

theorem pieces5_14_5 : testCoreAt 5 14 pieces5_14 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_14 (rev : ReverseAll) : idRow lowIds (routeAt 5 14) = archivedAt 5 14 :=
  all_pieces_sound rev 5 14 pieces5_14 pieces5_14_0 pieces5_14_1 pieces5_14_2 pieces5_14_3 pieces5_14_4 pieces5_14_5
#print axioms proof5_14
end AK3.FactorBridge
