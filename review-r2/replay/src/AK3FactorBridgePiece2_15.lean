import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_15 : RowPieces :=
  ⟨⟨1162,1163,[1139, 1140, 1147, 1148, 1149, 1162],[121, 122, 847, 848, 1163]⟩,⟨1165,1188,[1139, 1140, 1165],[1179, 1180, 1181, 1182, 121, 122, 1183, 1184, 1185, 786, 787, 1186, 1187, 1188]⟩,1140,[1139, 1140],[1189, 1190, 1191, 1164, 1192, 1193, 1194, 1113, 1195]⟩
theorem pieces2_15_0 : testA (routeAt 2 15).left pieces2_15.left = true := by decide +kernel
theorem pieces2_15_1 : testB (routeAt 2 15).left pieces2_15.left = true := by decide +kernel
theorem pieces2_15_2 : testA (routeAt 2 15).right pieces2_15.right = true := by decide +kernel
theorem pieces2_15_3 : testB (routeAt 2 15).right pieces2_15.right = true := by decide +kernel
theorem pieces2_15_4 : testPre (routeAt 2 15) pieces2_15 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 15 = (1192, 1195) := by
  have hr : AK3.FactorLower.Shortlist.roots2[15]? = some (663, 666) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 15) pieces2_15.left.last pieces2_15.right.last pieces2_15.prefixResult pieces2_15.coreReceipt ==
    some ((1192, 1195),[])) = true := by decide +kernel

theorem pieces2_15_5 : testCoreAt 2 15 pieces2_15 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_15 (rev : ReverseAll) : idRow lowIds (routeAt 2 15) = archivedAt 2 15 :=
  all_pieces_sound rev 2 15 pieces2_15 pieces2_15_0 pieces2_15_1 pieces2_15_2 pieces2_15_3 pieces2_15_4 pieces2_15_5
#print axioms proof2_15
end AK3.FactorBridge
