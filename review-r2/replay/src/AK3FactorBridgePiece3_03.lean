import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_03 : RowPieces :=
  ⟨⟨1399,1400,[1370, 1371, 1382, 1383, 1384, 1399],[1373, 1374, 1386, 1387, 1400]⟩,⟨1402,1431,[1370, 1371, 1402],[1422, 1423, 1424, 1425, 1373, 1374, 1426, 1427, 1428, 1334, 1335, 1429, 1430, 1431]⟩,1371,[1370, 1371],[1432, 1433, 1434, 1401, 1435, 1436, 1437, 1342, 1438]⟩
theorem pieces3_03_0 : testA (routeAt 3 3).left pieces3_03.left = true := by decide +kernel
theorem pieces3_03_1 : testB (routeAt 3 3).left pieces3_03.left = true := by decide +kernel
theorem pieces3_03_2 : testA (routeAt 3 3).right pieces3_03.right = true := by decide +kernel
theorem pieces3_03_3 : testB (routeAt 3 3).right pieces3_03.right = true := by decide +kernel
theorem pieces3_03_4 : testPre (routeAt 3 3) pieces3_03 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 3 = (1435, 1438) := by
  have hr : AK3.FactorLower.Shortlist.roots3[3]? = some (202, 205) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 3) pieces3_03.left.last pieces3_03.right.last pieces3_03.prefixResult pieces3_03.coreReceipt ==
    some ((1435, 1438),[])) = true := by decide +kernel

theorem pieces3_03_5 : testCoreAt 3 3 pieces3_03 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_03 (rev : ReverseAll) : idRow lowIds (routeAt 3 3) = archivedAt 3 3 :=
  all_pieces_sound rev 3 3 pieces3_03 pieces3_03_0 pieces3_03_1 pieces3_03_2 pieces3_03_3 pieces3_03_4 pieces3_03_5
#print axioms proof3_03
end AK3.FactorBridge
