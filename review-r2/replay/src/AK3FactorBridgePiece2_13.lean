import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_13 : RowPieces :=
  ⟨⟨1088,1089,[1067, 1068, 1069, 1070, 1071, 1072, 1073, 1085, 1086, 1087, 1088],[659, 660, 768, 769, 1089]⟩,⟨1101,1124,[1067, 1068, 1069, 1070, 1071, 1072, 1073, 1101],[1115, 1116, 1117, 1118, 659, 660, 1119, 1120, 1121, 779, 780, 1122, 1123, 1124]⟩,1073,[1067, 1068, 1069, 1070, 1071, 1072, 1073],[1125, 1126, 1127, 1100, 1128, 1129, 1130, 1042, 1131]⟩
theorem pieces2_13_0 : testA (routeAt 2 13).left pieces2_13.left = true := by decide +kernel
theorem pieces2_13_1 : testB (routeAt 2 13).left pieces2_13.left = true := by decide +kernel
theorem pieces2_13_2 : testA (routeAt 2 13).right pieces2_13.right = true := by decide +kernel
theorem pieces2_13_3 : testB (routeAt 2 13).right pieces2_13.right = true := by decide +kernel
theorem pieces2_13_4 : testPre (routeAt 2 13) pieces2_13 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 13 = (1128, 1131) := by
  have hr : AK3.FactorLower.Shortlist.roots2[13]? = some (597, 600) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 13) pieces2_13.left.last pieces2_13.right.last pieces2_13.prefixResult pieces2_13.coreReceipt ==
    some ((1128, 1131),[])) = true := by decide +kernel

theorem pieces2_13_5 : testCoreAt 2 13 pieces2_13 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_13 (rev : ReverseAll) : idRow lowIds (routeAt 2 13) = archivedAt 2 13 :=
  all_pieces_sound rev 2 13 pieces2_13 pieces2_13_0 pieces2_13_1 pieces2_13_2 pieces2_13_3 pieces2_13_4 pieces2_13_5
#print axioms proof2_13
end AK3.FactorBridge
