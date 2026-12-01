import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces5_08 : RowPieces :=
  ⟨⟨2922,2925,[2906, 2920, 2921, 2922],[88, 89, 2923, 2924, 2925]⟩,⟨2933,2955,[2926, 2927, 2928, 2929, 2930, 2931, 2932, 2933],[2949, 2950, 2951, 2952, 617, 618, 2953, 2954, 2955]⟩,56,[],[2958, 2956, 2957, 2959, 2960, 2961, 2962, 2963, 2964, 2965]⟩
theorem pieces5_08_0 : testA (routeAt 5 8).left pieces5_08.left = true := by decide +kernel
theorem pieces5_08_1 : testB (routeAt 5 8).left pieces5_08.left = true := by decide +kernel
theorem pieces5_08_2 : testA (routeAt 5 8).right pieces5_08.right = true := by decide +kernel
theorem pieces5_08_3 : testB (routeAt 5 8).right pieces5_08.right = true := by decide +kernel
theorem pieces5_08_4 : testPre (routeAt 5 8) pieces5_08 = true := by decide +kernel
private theorem archived_pair : archivedAt 5 8 = (2961, 2965) := by
  have hr : AK3.FactorLower.planSixRoots[8]? = some (454, 458) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert5,Array.getElem?_append,Array.size_append,sz_oldIds5_0,sz_oldIds5_1,sz_oldIds5_2,sz_oldIds5_3,sz_oldIds5_4,sz_oldIds5_5,sz_oldIds5_6,sz_oldIds5_7,sz_oldIds5_8]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 5 8) pieces5_08.left.last pieces5_08.right.last pieces5_08.prefixResult pieces5_08.coreReceipt ==
    some ((2961, 2965),[])) = true := by decide +kernel

theorem pieces5_08_5 : testCoreAt 5 8 pieces5_08 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof5_08 (rev : ReverseAll) : idRow lowIds (routeAt 5 8) = archivedAt 5 8 :=
  all_pieces_sound rev 5 8 pieces5_08 pieces5_08_0 pieces5_08_1 pieces5_08_2 pieces5_08_3 pieces5_08_4 pieces5_08_5
#print axioms proof5_08
end AK3.FactorBridge
