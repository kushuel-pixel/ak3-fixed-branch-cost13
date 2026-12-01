import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_16 : RowPieces :=
  ⟨⟨3255,3258,[3233, 3250, 3251, 3252, 582, 583, 3253, 3254, 3255],[698, 699, 3256, 3257, 3258]⟩,⟨3266,3288,[3259, 3260, 3261, 3262, 3263, 3264, 3265, 3266],[3282, 3283, 3284, 3285, 2581, 2582, 3286, 3287, 3288]⟩,35,[],[3291, 3289, 3290, 3292, 3293, 3294, 3295, 3296, 3297, 3298]⟩
theorem pieces5_16_0 : testA (routeAt 5 16).left pieces5_16.left = true := by decide +kernel
theorem pieces5_16_1 : testB (routeAt 5 16).left pieces5_16.left = true := by decide +kernel
theorem pieces5_16_2 : testA (routeAt 5 16).right pieces5_16.right = true := by decide +kernel
theorem pieces5_16_3 : testB (routeAt 5 16).right pieces5_16.right = true := by decide +kernel
theorem pieces5_16_4 : testPre (routeAt 5 16) pieces5_16 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 16 = (3294, 3298) := by
  have hr : AK3.FactorLower.planSixRoots[16]? = some (809, 813) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 16) pieces5_16.left.last pieces5_16.right.last pieces5_16.prefixResult pieces5_16.coreReceipt ==
    some ((3294, 3298),[])) = true := by decide +kernel

theorem pieces5_16_5 : testCoreAt 5 16 pieces5_16 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_16 (rev : ReverseAll) : idRow lowIds (routeAt 5 16) = archivedAt 5 16 :=
  all_pieces_sound rev 5 16 pieces5_16 pieces5_16_0 pieces5_16_1 pieces5_16_2 pieces5_16_3 pieces5_16_4 pieces5_16_5
#print axioms proof5_16
end AK3.FactorBridge
