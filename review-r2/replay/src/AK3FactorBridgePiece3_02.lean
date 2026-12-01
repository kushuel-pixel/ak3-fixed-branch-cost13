import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_02 : RowPieces :=
  ⟨⟨1366,1369,[1344, 1361, 1362, 1363, 1285, 1286, 1364, 1365, 1366],[1323, 1324, 1367, 1368, 1369]⟩,⟨1372,1388,[1370, 1371, 1372],[1382, 1383, 1384, 1385, 1373, 1374, 1386, 1387, 1388]⟩,25,[],[1391, 1389, 1390, 1392, 1393, 1394, 1395, 1396, 1397, 1398]⟩
theorem pieces3_02_0 : testA (routeAt 3 2).left pieces3_02.left = true := by decide +kernel
theorem pieces3_02_1 : testB (routeAt 3 2).left pieces3_02.left = true := by decide +kernel
theorem pieces3_02_2 : testA (routeAt 3 2).right pieces3_02.right = true := by decide +kernel
theorem pieces3_02_3 : testB (routeAt 3 2).right pieces3_02.right = true := by decide +kernel
theorem pieces3_02_4 : testPre (routeAt 3 2) pieces3_02 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 2 = (1394, 1398) := by
  have hr : AK3.FactorLower.Shortlist.roots3[2]? = some (155, 159) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 2) pieces3_02.left.last pieces3_02.right.last pieces3_02.prefixResult pieces3_02.coreReceipt ==
    some ((1394, 1398),[])) = true := by decide +kernel

theorem pieces3_02_5 : testCoreAt 3 2 pieces3_02 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_02 (rev : ReverseAll) : idRow lowIds (routeAt 3 2) = archivedAt 3 2 :=
  all_pieces_sound rev 3 2 pieces3_02 pieces3_02_0 pieces3_02_1 pieces3_02_2 pieces3_02_3 pieces3_02_4 pieces3_02_5
#print axioms proof3_02
end AK3.FactorBridge
