import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_00 : RowPieces :=
  ⟨⟨2603,2606,[2597, 2598, 2599, 2600, 2581, 2582, 2601, 2602, 2603],[228, 229, 2604, 2605, 2606]⟩,⟨2614,2629,[2607, 2608, 2609, 2610, 2611, 2612, 2613, 2614],[2626, 2627, 2628, 2629]⟩,47,[],[2632, 2630, 2631, 2633, 2634, 2635, 2636, 2637, 2638, 2639]⟩
theorem pieces5_00_0 : testA (routeAt 5 0).left pieces5_00.left = true := by decide +kernel
theorem pieces5_00_1 : testB (routeAt 5 0).left pieces5_00.left = true := by decide +kernel
theorem pieces5_00_2 : testA (routeAt 5 0).right pieces5_00.right = true := by decide +kernel
theorem pieces5_00_3 : testB (routeAt 5 0).right pieces5_00.right = true := by decide +kernel
theorem pieces5_00_4 : testPre (routeAt 5 0) pieces5_00 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 0 = (2635, 2639) := by
  have hr : AK3.FactorLower.planSixRoots[0]? = some (73, 77) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 0) pieces5_00.left.last pieces5_00.right.last pieces5_00.prefixResult pieces5_00.coreReceipt ==
    some ((2635, 2639),[])) = true := by decide +kernel

theorem pieces5_00_5 : testCoreAt 5 0 pieces5_00 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_00 (rev : ReverseAll) : idRow lowIds (routeAt 5 0) = archivedAt 5 0 :=
  all_pieces_sound rev 5 0 pieces5_00 pieces5_00_0 pieces5_00_1 pieces5_00_2 pieces5_00_3 pieces5_00_4 pieces5_00_5
#print axioms proof5_00
end AK3.FactorBridge
