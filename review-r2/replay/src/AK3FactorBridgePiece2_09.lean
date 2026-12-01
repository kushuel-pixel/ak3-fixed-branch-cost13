import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_09 : RowPieces :=
  ⟨⟨959,960,[936, 937, 944, 945, 946, 959],[584, 585, 600, 601, 960]⟩,⟨962,985,[936, 937, 962],[976, 977, 978, 979, 584, 585, 980, 981, 982, 610, 611, 983, 984, 985]⟩,937,[936, 937],[986, 987, 988, 961, 989, 990, 991, 908, 992]⟩
theorem pieces2_09_0 : testA (routeAt 2 9).left pieces2_09.left = true := by decide +kernel
theorem pieces2_09_1 : testB (routeAt 2 9).left pieces2_09.left = true := by decide +kernel
theorem pieces2_09_2 : testA (routeAt 2 9).right pieces2_09.right = true := by decide +kernel
theorem pieces2_09_3 : testB (routeAt 2 9).right pieces2_09.right = true := by decide +kernel
theorem pieces2_09_4 : testPre (routeAt 2 9) pieces2_09 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 9 = (989, 992) := by
  have hr : AK3.FactorLower.Shortlist.roots2[9]? = some (457, 460) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 9) pieces2_09.left.last pieces2_09.right.last pieces2_09.prefixResult pieces2_09.coreReceipt ==
    some ((989, 992),[])) = true := by decide +kernel

theorem pieces2_09_5 : testCoreAt 2 9 pieces2_09 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_09 (rev : ReverseAll) : idRow lowIds (routeAt 2 9) = archivedAt 2 9 :=
  all_pieces_sound rev 2 9 pieces2_09 pieces2_09_0 pieces2_09_1 pieces2_09_2 pieces2_09_3 pieces2_09_4 pieces2_09_5
#print axioms proof2_09
end AK3.FactorBridge
