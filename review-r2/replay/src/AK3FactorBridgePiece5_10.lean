import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_10 : RowPieces :=
  ⟨⟨3010,3013,[2988, 3005, 3006, 3007, 617, 618, 3008, 3009, 3010],[779, 780, 3011, 3012, 3013]⟩,⟨3021,3043,[3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021],[3037, 3038, 3039, 3040, 610, 611, 3041, 3042, 3043]⟩,48,[],[3046, 3044, 3045, 3047, 3048, 3049, 3050, 3051, 3052, 3053]⟩
theorem pieces5_10_0 : testA (routeAt 5 10).left pieces5_10.left = true := by decide +kernel
theorem pieces5_10_1 : testB (routeAt 5 10).left pieces5_10.left = true := by decide +kernel
theorem pieces5_10_2 : testA (routeAt 5 10).right pieces5_10.right = true := by decide +kernel
theorem pieces5_10_3 : testB (routeAt 5 10).right pieces5_10.right = true := by decide +kernel
theorem pieces5_10_4 : testPre (routeAt 5 10) pieces5_10 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 10 = (3049, 3053) := by
  have hr : AK3.FactorLower.planSixRoots[10]? = some (547, 551) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 10) pieces5_10.left.last pieces5_10.right.last pieces5_10.prefixResult pieces5_10.coreReceipt ==
    some ((3049, 3053),[])) = true := by decide +kernel

theorem pieces5_10_5 : testCoreAt 5 10 pieces5_10 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_10 (rev : ReverseAll) : idRow lowIds (routeAt 5 10) = archivedAt 5 10 :=
  all_pieces_sound rev 5 10 pieces5_10 pieces5_10_0 pieces5_10_1 pieces5_10_2 pieces5_10_3 pieces5_10_4 pieces5_10_5
#print axioms proof5_10
end AK3.FactorBridge
