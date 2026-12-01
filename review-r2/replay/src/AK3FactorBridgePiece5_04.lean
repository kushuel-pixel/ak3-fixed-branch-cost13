import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_04 : RowPieces :=
  ⟨⟨2761,2764,[2739, 2756, 2757, 2758, 2122, 2123, 2759, 2760, 2761],[2001, 2002, 2762, 2763, 2764]⟩,⟨2772,2794,[2765, 2766, 2767, 2768, 2769, 2770, 2771, 2772],[2788, 2789, 2790, 2791, 264, 265, 2792, 2793, 2794]⟩,18,[],[2797, 2795, 2796, 2798, 2799, 2800, 2801, 2802, 2803, 2804]⟩
theorem pieces5_04_0 : testA (routeAt 5 4).left pieces5_04.left = true := by decide +kernel
theorem pieces5_04_1 : testB (routeAt 5 4).left pieces5_04.left = true := by decide +kernel
theorem pieces5_04_2 : testA (routeAt 5 4).right pieces5_04.right = true := by decide +kernel
theorem pieces5_04_3 : testB (routeAt 5 4).right pieces5_04.right = true := by decide +kernel
theorem pieces5_04_4 : testPre (routeAt 5 4) pieces5_04 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 4 = (2800, 2804) := by
  have hr : AK3.FactorLower.planSixRoots[4]? = some (275, 279) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 4) pieces5_04.left.last pieces5_04.right.last pieces5_04.prefixResult pieces5_04.coreReceipt ==
    some ((2800, 2804),[])) = true := by decide +kernel

theorem pieces5_04_5 : testCoreAt 5 4 pieces5_04 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_04 (rev : ReverseAll) : idRow lowIds (routeAt 5 4) = archivedAt 5 4 :=
  all_pieces_sound rev 5 4 pieces5_04 pieces5_04_0 pieces5_04_1 pieces5_04_2 pieces5_04_3 pieces5_04_4 pieces5_04_5
#print axioms proof5_04
end AK3.FactorBridge
