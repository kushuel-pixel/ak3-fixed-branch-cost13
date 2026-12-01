import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_05 : RowPieces :=
  ⟨⟨2806,2807,[2765, 2766, 2768, 2769, 2770, 2771, 2805, 2788, 2789, 2790, 2806],[264, 265, 2792, 2793, 2807]⟩,⟨2809,2835,[2765, 2766, 2768, 2769, 2770, 2771, 2805, 2809],[2826, 2827, 2828, 2829, 264, 265, 2830, 2831, 2832, 2810, 2811, 2833, 2834, 2835]⟩,2805,[2765, 2766, 2768, 2769, 2770, 2771, 2805],[2836, 2837, 2838, 2808, 2839, 2840, 2841, 2737, 2842]⟩
theorem pieces5_05_0 : testA (routeAt 5 5).left pieces5_05.left = true := by decide +kernel
theorem pieces5_05_1 : testB (routeAt 5 5).left pieces5_05.left = true := by decide +kernel
theorem pieces5_05_2 : testA (routeAt 5 5).right pieces5_05.right = true := by decide +kernel
theorem pieces5_05_3 : testB (routeAt 5 5).right pieces5_05.right = true := by decide +kernel
theorem pieces5_05_4 : testPre (routeAt 5 5) pieces5_05 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 5 = (2839, 2842) := by
  have hr : AK3.FactorLower.planSixRoots[5]? = some (316, 319) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 5) pieces5_05.left.last pieces5_05.right.last pieces5_05.prefixResult pieces5_05.coreReceipt ==
    some ((2839, 2842),[])) = true := by decide +kernel

theorem pieces5_05_5 : testCoreAt 5 5 pieces5_05 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_05 (rev : ReverseAll) : idRow lowIds (routeAt 5 5) = archivedAt 5 5 :=
  all_pieces_sound rev 5 5 pieces5_05 pieces5_05_0 pieces5_05_1 pieces5_05_2 pieces5_05_3 pieces5_05_4 pieces5_05_5
#print axioms proof5_05
end AK3.FactorBridge
