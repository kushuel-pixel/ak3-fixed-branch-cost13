import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_06 : RowPieces :=
  ⟨⟨2848,2851,[2826, 2843, 2844, 2845, 264, 265, 2846, 2847, 2848],[2810, 2811, 2849, 2850, 2851]⟩,⟨2859,2876,[2852, 2853, 2854, 2855, 2856, 2857, 2858, 2859],[2873, 2874, 2875, 2876]⟩,41,[],[2879, 2877, 2878, 2880, 2881, 2882, 2883, 2884, 2885, 2886]⟩
theorem pieces5_06_0 : testA (routeAt 5 6).left pieces5_06.left = true := by decide +kernel
theorem pieces5_06_1 : testB (routeAt 5 6).left pieces5_06.left = true := by decide +kernel
theorem pieces5_06_2 : testA (routeAt 5 6).right pieces5_06.right = true := by decide +kernel
theorem pieces5_06_3 : testB (routeAt 5 6).right pieces5_06.right = true := by decide +kernel
theorem pieces5_06_4 : testPre (routeAt 5 6) pieces5_06 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 6 = (2882, 2886) := by
  have hr : AK3.FactorLower.planSixRoots[6]? = some (365, 369) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 6) pieces5_06.left.last pieces5_06.right.last pieces5_06.prefixResult pieces5_06.coreReceipt ==
    some ((2882, 2886),[])) = true := by decide +kernel

theorem pieces5_06_5 : testCoreAt 5 6 pieces5_06 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_06 (rev : ReverseAll) : idRow lowIds (routeAt 5 6) = archivedAt 5 6 :=
  all_pieces_sound rev 5 6 pieces5_06 pieces5_06_0 pieces5_06_1 pieces5_06_2 pieces5_06_3 pieces5_06_4 pieces5_06_5
#print axioms proof5_06
end AK3.FactorBridge
