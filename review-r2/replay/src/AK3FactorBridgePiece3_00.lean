import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_00 : RowPieces :=
  ⟨⟨1274,1277,[1269, 1270, 1271, 1257, 1258, 1272, 1273, 1274],[1259, 1260, 1275, 1276, 1277]⟩,⟨1284,1310,[1278, 1279, 1280, 1281, 1282, 1283, 1284],[1304, 1305, 1306, 1307, 1285, 1286, 1308, 1309, 1310]⟩,0,[],[1313, 1311, 1312, 1314, 1315, 1316, 1317, 1318, 1319, 1320]⟩
theorem pieces3_00_0 : testA (routeAt 3 0).left pieces3_00.left = true := by decide +kernel
theorem pieces3_00_1 : testB (routeAt 3 0).left pieces3_00.left = true := by decide +kernel
theorem pieces3_00_2 : testA (routeAt 3 0).right pieces3_00.right = true := by decide +kernel
theorem pieces3_00_3 : testB (routeAt 3 0).right pieces3_00.right = true := by decide +kernel
theorem pieces3_00_4 : testPre (routeAt 3 0) pieces3_00 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 0 = (1316, 1320) := by
  have hr : AK3.FactorLower.Shortlist.roots3[0]? = some (71, 75) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 0) pieces3_00.left.last pieces3_00.right.last pieces3_00.prefixResult pieces3_00.coreReceipt ==
    some ((1316, 1320),[])) = true := by decide +kernel

theorem pieces3_00_5 : testCoreAt 3 0 pieces3_00 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_00 (rev : ReverseAll) : idRow lowIds (routeAt 3 0) = archivedAt 3 0 :=
  all_pieces_sound rev 3 0 pieces3_00 pieces3_00_0 pieces3_00_1 pieces3_00_2 pieces3_00_3 pieces3_00_4 pieces3_00_5
#print axioms proof3_00
end AK3.FactorBridge
