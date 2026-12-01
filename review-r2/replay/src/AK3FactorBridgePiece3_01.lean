import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_01 : RowPieces :=
  ⟨⟨1307,1310,[1278, 1279, 1280, 1281, 1282, 1283, 1284, 1304, 1305, 1306, 1307],[1285, 1286, 1308, 1309, 1310]⟩,⟨1322,1353,[1278, 1279, 1280, 1281, 1282, 1283, 1284, 1322],[1344, 1345, 1346, 1347, 1285, 1286, 1348, 1349, 1350, 1323, 1324, 1351, 1352, 1353]⟩,1284,[1278, 1279, 1280, 1281, 1282, 1283, 1284],[1354, 1355, 1356, 1321, 1357, 1358, 1359, 1267, 1360]⟩
theorem pieces3_01_0 : testA (routeAt 3 1).left pieces3_01.left = true := by decide +kernel
theorem pieces3_01_1 : testB (routeAt 3 1).left pieces3_01.left = true := by decide +kernel
theorem pieces3_01_2 : testA (routeAt 3 1).right pieces3_01.right = true := by decide +kernel
theorem pieces3_01_3 : testB (routeAt 3 1).right pieces3_01.right = true := by decide +kernel
theorem pieces3_01_4 : testPre (routeAt 3 1) pieces3_01 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 1 = (1357, 1360) := by
  have hr : AK3.FactorLower.Shortlist.roots3[1]? = some (116, 119) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 1) pieces3_01.left.last pieces3_01.right.last pieces3_01.prefixResult pieces3_01.coreReceipt ==
    some ((1357, 1360),[])) = true := by decide +kernel

theorem pieces3_01_5 : testCoreAt 3 1 pieces3_01 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_01 (rev : ReverseAll) : idRow lowIds (routeAt 3 1) = archivedAt 3 1 :=
  all_pieces_sound rev 3 1 pieces3_01 pieces3_01_0 pieces3_01_1 pieces3_01_2 pieces3_01_3 pieces3_01_4 pieces3_01_5
#print axioms proof3_01
end AK3.FactorBridge
