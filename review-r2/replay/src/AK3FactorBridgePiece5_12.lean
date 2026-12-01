import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_12 : RowPieces :=
  ⟨⟨3095,3098,[3073, 3090, 3091, 3092, 610, 611, 3093, 3094, 3095],[659, 660, 3096, 3097, 3098]⟩,⟨3106,3121,[3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106],[3118, 3119, 3120, 3121]⟩,43,[],[3124, 3122, 3123, 3125, 3126, 3127, 3128, 3129, 3130, 3131]⟩
theorem pieces5_12_0 : testA (routeAt 5 12).left pieces5_12.left = true := by decide +kernel
theorem pieces5_12_1 : testB (routeAt 5 12).left pieces5_12.left = true := by decide +kernel
theorem pieces5_12_2 : testA (routeAt 5 12).right pieces5_12.right = true := by decide +kernel
theorem pieces5_12_3 : testB (routeAt 5 12).right pieces5_12.right = true := by decide +kernel
theorem pieces5_12_4 : testPre (routeAt 5 12) pieces5_12 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 12 = (3127, 3131) := by
  have hr : AK3.FactorLower.planSixRoots[12]? = some (629, 633) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 12) pieces5_12.left.last pieces5_12.right.last pieces5_12.prefixResult pieces5_12.coreReceipt ==
    some ((3127, 3131),[])) = true := by decide +kernel

theorem pieces5_12_5 : testCoreAt 5 12 pieces5_12 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_12 (rev : ReverseAll) : idRow lowIds (routeAt 5 12) = archivedAt 5 12 :=
  all_pieces_sound rev 5 12 pieces5_12 pieces5_12_0 pieces5_12_1 pieces5_12_2 pieces5_12_3 pieces5_12_4 pieces5_12_5
#print axioms proof5_12
end AK3.FactorBridge
