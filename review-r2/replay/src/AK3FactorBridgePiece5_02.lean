import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_02 : RowPieces :=
  ⟨⟨2675,2678,[2659, 2673, 2674, 2675],[1463, 1464, 2676, 2677, 2678]⟩,⟨2686,2706,[2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686],[2700, 2701, 2702, 2703, 2122, 2123, 2704, 2705, 2706]⟩,17,[],[2709, 2707, 2708, 2710, 2711, 2712, 2713, 2714, 2715, 2716]⟩
theorem pieces5_02_0 : testA (routeAt 5 2).left pieces5_02.left = true := by decide +kernel
theorem pieces5_02_1 : testB (routeAt 5 2).left pieces5_02.left = true := by decide +kernel
theorem pieces5_02_2 : testA (routeAt 5 2).right pieces5_02.right = true := by decide +kernel
theorem pieces5_02_3 : testB (routeAt 5 2).right pieces5_02.right = true := by decide +kernel
theorem pieces5_02_4 : testPre (routeAt 5 2) pieces5_02 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 2 = (2712, 2716) := by
  have hr : AK3.FactorLower.planSixRoots[2]? = some (176, 180) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 2) pieces5_02.left.last pieces5_02.right.last pieces5_02.prefixResult pieces5_02.coreReceipt ==
    some ((2712, 2716),[])) = true := by decide +kernel

theorem pieces5_02_5 : testCoreAt 5 2 pieces5_02 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_02 (rev : ReverseAll) : idRow lowIds (routeAt 5 2) = archivedAt 5 2 :=
  all_pieces_sound rev 5 2 pieces5_02 pieces5_02_0 pieces5_02_1 pieces5_02_2 pieces5_02_3 pieces5_02_4 pieces5_02_5
#print axioms proof5_02
end AK3.FactorBridge
