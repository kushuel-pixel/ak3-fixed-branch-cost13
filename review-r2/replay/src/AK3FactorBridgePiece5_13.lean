import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_13 : RowPieces :=
  ⟨⟨3133,3133,[3099, 3100, 3102, 3103, 3104, 3105, 3132, 3118, 3119, 3120, 3133],[]⟩,⟨3135,3157,[3099, 3100, 3102, 3103, 3104, 3105, 3132, 3135],[3151, 3152, 3153, 3154, 1259, 1260, 3155, 3156, 3157]⟩,3132,[3099, 3100, 3102, 3103, 3104, 3105, 3132],[3158, 3159, 3160, 3134, 3161, 3162, 3163, 3071, 3164]⟩
theorem pieces5_13_0 : testA (routeAt 5 13).left pieces5_13.left = true := by decide +kernel
theorem pieces5_13_1 : testB (routeAt 5 13).left pieces5_13.left = true := by decide +kernel
theorem pieces5_13_2 : testA (routeAt 5 13).right pieces5_13.right = true := by decide +kernel
theorem pieces5_13_3 : testB (routeAt 5 13).right pieces5_13.right = true := by decide +kernel
theorem pieces5_13_4 : testPre (routeAt 5 13) pieces5_13 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 13 = (3161, 3164) := by
  have hr : AK3.FactorLower.planSixRoots[13]? = some (670, 673) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 13) pieces5_13.left.last pieces5_13.right.last pieces5_13.prefixResult pieces5_13.coreReceipt ==
    some ((3161, 3164),[])) = true := by decide +kernel

theorem pieces5_13_5 : testCoreAt 5 13 pieces5_13 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_13 (rev : ReverseAll) : idRow lowIds (routeAt 5 13) = archivedAt 5 13 :=
  all_pieces_sound rev 5 13 pieces5_13 pieces5_13_0 pieces5_13_1 pieces5_13_2 pieces5_13_3 pieces5_13_4 pieces5_13_5
#print axioms proof5_13
end AK3.FactorBridge
