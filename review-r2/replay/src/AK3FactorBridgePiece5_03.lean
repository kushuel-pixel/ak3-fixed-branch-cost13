import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_03 : RowPieces :=
  ⟨⟨2718,2719,[2679, 2680, 2682, 2683, 2684, 2685, 2717, 2700, 2701, 2702, 2718],[2122, 2123, 2704, 2705, 2719]⟩,⟨2721,2748,[2679, 2680, 2682, 2683, 2684, 2685, 2717, 2721],[2739, 2740, 2741, 2742, 2122, 2123, 2743, 2744, 2745, 2001, 2002, 2746, 2747, 2748]⟩,2717,[2679, 2680, 2682, 2683, 2684, 2685, 2717],[2749, 2750, 2751, 2720, 2752, 2753, 2754, 2657, 2755]⟩
theorem pieces5_03_0 : testA (routeAt 5 3).left pieces5_03.left = true := by decide +kernel
theorem pieces5_03_1 : testB (routeAt 5 3).left pieces5_03.left = true := by decide +kernel
theorem pieces5_03_2 : testA (routeAt 5 3).right pieces5_03.right = true := by decide +kernel
theorem pieces5_03_3 : testB (routeAt 5 3).right pieces5_03.right = true := by decide +kernel
theorem pieces5_03_4 : testPre (routeAt 5 3) pieces5_03 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 3 = (2752, 2755) := by
  have hr : AK3.FactorLower.planSixRoots[3]? = some (220, 223) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 3) pieces5_03.left.last pieces5_03.right.last pieces5_03.prefixResult pieces5_03.coreReceipt ==
    some ((2752, 2755),[])) = true := by decide +kernel

theorem pieces5_03_5 : testCoreAt 5 3 pieces5_03 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_03 (rev : ReverseAll) : idRow lowIds (routeAt 5 3) = archivedAt 5 3 :=
  all_pieces_sound rev 5 3 pieces5_03 pieces5_03_0 pieces5_03_1 pieces5_03_2 pieces5_03_3 pieces5_03_4 pieces5_03_5
#print axioms proof5_03
end AK3.FactorBridge
