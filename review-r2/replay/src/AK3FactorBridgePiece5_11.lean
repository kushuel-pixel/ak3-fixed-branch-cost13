import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_11 : RowPieces :=
  ⟨⟨3055,3056,[3014, 3015, 3017, 3018, 3019, 3020, 3054, 3037, 3038, 3039, 3055],[610, 611, 3041, 3042, 3056]⟩,⟨3058,3082,[3014, 3015, 3017, 3018, 3019, 3020, 3054, 3058],[3073, 3074, 3075, 3076, 610, 611, 3077, 3078, 3079, 659, 660, 3080, 3081, 3082]⟩,3054,[3014, 3015, 3017, 3018, 3019, 3020, 3054],[3083, 3084, 3085, 3057, 3086, 3087, 3088, 2986, 3089]⟩
theorem pieces5_11_0 : testA (routeAt 5 11).left pieces5_11.left = true := by decide +kernel
theorem pieces5_11_1 : testB (routeAt 5 11).left pieces5_11.left = true := by decide +kernel
theorem pieces5_11_2 : testA (routeAt 5 11).right pieces5_11.right = true := by decide +kernel
theorem pieces5_11_3 : testB (routeAt 5 11).right pieces5_11.right = true := by decide +kernel
theorem pieces5_11_4 : testPre (routeAt 5 11) pieces5_11 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 11 = (3086, 3089) := by
  have hr : AK3.FactorLower.planSixRoots[11]? = some (587, 590) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 11) pieces5_11.left.last pieces5_11.right.last pieces5_11.prefixResult pieces5_11.coreReceipt ==
    some ((3086, 3089),[])) = true := by decide +kernel

theorem pieces5_11_5 : testCoreAt 5 11 pieces5_11 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_11 (rev : ReverseAll) : idRow lowIds (routeAt 5 11) = archivedAt 5 11 :=
  all_pieces_sound rev 5 11 pieces5_11 pieces5_11_0 pieces5_11_1 pieces5_11_2 pieces5_11_3 pieces5_11_4 pieces5_11_5
#print axioms proof5_11
end AK3.FactorBridge
