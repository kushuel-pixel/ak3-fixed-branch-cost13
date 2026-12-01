import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_11 : RowPieces :=
  ⟨⟨1035,1036,[1000, 1001, 1003, 1004, 1005, 1006, 1034, 1019, 1020, 1021, 1035],[648, 649, 692, 693, 1036]⟩,⟨1034,1053,[1000, 1001, 1003, 1004, 1005, 1006, 1034],[1044, 1045, 1046, 1047, 648, 649, 1048, 1049, 1050, 698, 699, 1051, 1052, 1053]⟩,1034,[1000, 1001, 1003, 1004, 1005, 1006, 1034],[1054, 1055, 1056, 1037, 1057, 1058, 1059, 974, 1060]⟩
theorem pieces2_11_0 : testA (routeAt 2 11).left pieces2_11.left = true := by decide +kernel
theorem pieces2_11_1 : testB (routeAt 2 11).left pieces2_11.left = true := by decide +kernel
theorem pieces2_11_2 : testA (routeAt 2 11).right pieces2_11.right = true := by decide +kernel
theorem pieces2_11_3 : testB (routeAt 2 11).right pieces2_11.right = true := by decide +kernel
theorem pieces2_11_4 : testPre (routeAt 2 11) pieces2_11 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 11 = (1057, 1060) := by
  have hr : AK3.FactorLower.Shortlist.roots2[11]? = some (525, 528) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 11) pieces2_11.left.last pieces2_11.right.last pieces2_11.prefixResult pieces2_11.coreReceipt ==
    some ((1057, 1060),[])) = true := by decide +kernel

theorem pieces2_11_5 : testCoreAt 2 11 pieces2_11 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_11 (rev : ReverseAll) : idRow lowIds (routeAt 2 11) = archivedAt 2 11 :=
  all_pieces_sound rev 2 11 pieces2_11 pieces2_11_0 pieces2_11_1 pieces2_11_2 pieces2_11_3 pieces2_11_4 pieces2_11_5
#print axioms proof2_11
end AK3.FactorBridge
