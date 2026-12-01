import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_07 : RowPieces :=
  ⟨⟨2888,2888,[2852, 2853, 2855, 2856, 2857, 2858, 2887, 2873, 2874, 2875, 2888],[]⟩,⟨2890,2912,[2852, 2853, 2855, 2856, 2857, 2858, 2887, 2890],[2906, 2907, 2908, 2909, 88, 89, 2910, 2911, 2912]⟩,2887,[2852, 2853, 2855, 2856, 2857, 2858, 2887],[2913, 2914, 2915, 2889, 2916, 2917, 2918, 2824, 2919]⟩
theorem pieces5_07_0 : testA (routeAt 5 7).left pieces5_07.left = true := by decide +kernel
theorem pieces5_07_1 : testB (routeAt 5 7).left pieces5_07.left = true := by decide +kernel
theorem pieces5_07_2 : testA (routeAt 5 7).right pieces5_07.right = true := by decide +kernel
theorem pieces5_07_3 : testB (routeAt 5 7).right pieces5_07.right = true := by decide +kernel
theorem pieces5_07_4 : testPre (routeAt 5 7) pieces5_07 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 7 = (2916, 2919) := by
  have hr : AK3.FactorLower.planSixRoots[7]? = some (406, 409) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 7) pieces5_07.left.last pieces5_07.right.last pieces5_07.prefixResult pieces5_07.coreReceipt ==
    some ((2916, 2919),[])) = true := by decide +kernel

theorem pieces5_07_5 : testCoreAt 5 7 pieces5_07 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_07 (rev : ReverseAll) : idRow lowIds (routeAt 5 7) = archivedAt 5 7 :=
  all_pieces_sound rev 5 7 pieces5_07 pieces5_07_0 pieces5_07_1 pieces5_07_2 pieces5_07_3 pieces5_07_4 pieces5_07_5
#print axioms proof5_07
end AK3.FactorBridge
