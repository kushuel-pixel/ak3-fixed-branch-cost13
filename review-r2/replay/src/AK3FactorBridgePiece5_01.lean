import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_01 : RowPieces :=
  ⟨⟨2641,2641,[2607, 2608, 2610, 2611, 2612, 2613, 2640, 2626, 2627, 2628, 2641],[]⟩,⟨2643,2665,[2607, 2608, 2610, 2611, 2612, 2613, 2640, 2643],[2659, 2660, 2661, 2662, 1463, 1464, 2663, 2664, 2665]⟩,2640,[2607, 2608, 2610, 2611, 2612, 2613, 2640],[2666, 2667, 2668, 2642, 2669, 2670, 2671, 2595, 2672]⟩
theorem pieces5_01_0 : testA (routeAt 5 1).left pieces5_01.left = true := by decide +kernel
theorem pieces5_01_1 : testB (routeAt 5 1).left pieces5_01.left = true := by decide +kernel
theorem pieces5_01_2 : testA (routeAt 5 1).right pieces5_01.right = true := by decide +kernel
theorem pieces5_01_3 : testB (routeAt 5 1).right pieces5_01.right = true := by decide +kernel
theorem pieces5_01_4 : testPre (routeAt 5 1) pieces5_01 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 1 = (2669, 2672) := by
  have hr : AK3.FactorLower.planSixRoots[1]? = some (118, 121) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 1) pieces5_01.left.last pieces5_01.right.last pieces5_01.prefixResult pieces5_01.coreReceipt ==
    some ((2669, 2672),[])) = true := by decide +kernel

theorem pieces5_01_5 : testCoreAt 5 1 pieces5_01 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_01 (rev : ReverseAll) : idRow lowIds (routeAt 5 1) = archivedAt 5 1 :=
  all_pieces_sound rev 5 1 pieces5_01 pieces5_01_0 pieces5_01_1 pieces5_01_2 pieces5_01_3 pieces5_01_4 pieces5_01_5
#print axioms proof5_01
end AK3.FactorBridge
