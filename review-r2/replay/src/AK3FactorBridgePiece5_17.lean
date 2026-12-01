import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_17 : RowPieces :=
  ⟨⟨3300,3301,[3259, 3260, 3262, 3263, 3264, 3265, 3299, 3282, 3283, 3284, 3300],[2581, 2582, 3286, 3287, 3301]⟩,⟨3303,3312,[3259, 3260, 3262, 3263, 3264, 3265, 3299, 3303],[2597, 3304, 3305, 3306, 2581, 2582, 3307, 3308, 3309, 228, 229, 3310, 3311, 3312]⟩,3299,[3259, 3260, 3262, 3263, 3264, 3265, 3299],[3313, 3314, 3315, 3302, 3316, 3317, 3318, 3231, 3319]⟩
theorem pieces5_17_0 : testA (routeAt 5 17).left pieces5_17.left = true := by decide +kernel
theorem pieces5_17_1 : testB (routeAt 5 17).left pieces5_17.left = true := by decide +kernel
theorem pieces5_17_2 : testA (routeAt 5 17).right pieces5_17.right = true := by decide +kernel
theorem pieces5_17_3 : testB (routeAt 5 17).right pieces5_17.right = true := by decide +kernel
theorem pieces5_17_4 : testPre (routeAt 5 17) pieces5_17 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 17 = (3316, 3319) := by
  have hr : AK3.FactorLower.planSixRoots[17]? = some (832, 835) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 17) pieces5_17.left.last pieces5_17.right.last pieces5_17.prefixResult pieces5_17.coreReceipt ==
    some ((3316, 3319),[])) = true := by decide +kernel

theorem pieces5_17_5 : testCoreAt 5 17 pieces5_17 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_17 (rev : ReverseAll) : idRow lowIds (routeAt 5 17) = archivedAt 5 17 :=
  all_pieces_sound rev 5 17 pieces5_17 pieces5_17_0 pieces5_17_1 pieces5_17_2 pieces5_17_3 pieces5_17_4 pieces5_17_5
#print axioms proof5_17
end AK3.FactorBridge
