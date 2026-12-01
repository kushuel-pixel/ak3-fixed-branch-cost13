import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_17 : RowPieces :=
  ⟨⟨1238,1239,[1203, 1204, 1206, 1207, 1208, 1209, 1237, 1222, 1223, 1224, 1238],[582, 583, 933, 934, 1239]⟩,⟨1237,1249,[1203, 1204, 1206, 1207, 1208, 1209, 1237],[594, 1241, 1242, 1243, 582, 583, 1244, 1245, 1246, 584, 585, 1247, 1248, 1249]⟩,1237,[1203, 1204, 1206, 1207, 1208, 1209, 1237],[1250, 1251, 1252, 1240, 1253, 1254, 1255, 1177, 1256]⟩
theorem pieces2_17_0 : testA (routeAt 2 17).left pieces2_17.left = true := by decide +kernel
theorem pieces2_17_1 : testB (routeAt 2 17).left pieces2_17.left = true := by decide +kernel
theorem pieces2_17_2 : testA (routeAt 2 17).right pieces2_17.right = true := by decide +kernel
theorem pieces2_17_3 : testB (routeAt 2 17).right pieces2_17.right = true := by decide +kernel
theorem pieces2_17_4 : testPre (routeAt 2 17) pieces2_17 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 17 = (1253, 1256) := by
  have hr : AK3.FactorLower.Shortlist.roots2[17]? = some (724, 727) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 17) pieces2_17.left.last pieces2_17.right.last pieces2_17.prefixResult pieces2_17.coreReceipt ==
    some ((1253, 1256),[])) = true := by decide +kernel

theorem pieces2_17_5 : testCoreAt 2 17 pieces2_17 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_17 (rev : ReverseAll) : idRow lowIds (routeAt 2 17) = archivedAt 2 17 :=
  all_pieces_sound rev 2 17 pieces2_17 pieces2_17_0 pieces2_17_1 pieces2_17_2 pieces2_17_3 pieces2_17_4 pieces2_17_5
#print axioms proof2_17
end AK3.FactorBridge
