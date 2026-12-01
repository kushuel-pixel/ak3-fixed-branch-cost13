import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_09 : RowPieces :=
  ⟨⟨2967,2968,[2926, 2927, 2929, 2930, 2931, 2932, 2966, 2949, 2950, 2951, 2967],[617, 618, 2953, 2954, 2968]⟩,⟨2970,2997,[2926, 2927, 2929, 2930, 2931, 2932, 2966, 2970],[2988, 2989, 2990, 2991, 617, 618, 2992, 2993, 2994, 779, 780, 2995, 2996, 2997]⟩,2966,[2926, 2927, 2929, 2930, 2931, 2932, 2966],[2998, 2999, 3000, 2969, 3001, 3002, 3003, 2904, 3004]⟩
theorem pieces5_09_0 : testA (routeAt 5 9).left pieces5_09.left = true := by decide +kernel
theorem pieces5_09_1 : testB (routeAt 5 9).left pieces5_09.left = true := by decide +kernel
theorem pieces5_09_2 : testA (routeAt 5 9).right pieces5_09.right = true := by decide +kernel
theorem pieces5_09_3 : testB (routeAt 5 9).right pieces5_09.right = true := by decide +kernel
theorem pieces5_09_4 : testPre (routeAt 5 9) pieces5_09 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 9 = (3001, 3004) := by
  have hr : AK3.FactorLower.planSixRoots[9]? = some (496, 499) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 9) pieces5_09.left.last pieces5_09.right.last pieces5_09.prefixResult pieces5_09.coreReceipt ==
    some ((3001, 3004),[])) = true := by decide +kernel

theorem pieces5_09_5 : testCoreAt 5 9 pieces5_09 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_09 (rev : ReverseAll) : idRow lowIds (routeAt 5 9) = archivedAt 5 9 :=
  all_pieces_sound rev 5 9 pieces5_09 pieces5_09_0 pieces5_09_1 pieces5_09_2 pieces5_09_3 pieces5_09_4 pieces5_09_5
#print axioms proof5_09
end AK3.FactorBridge
