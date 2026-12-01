import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_05 : RowPieces :=
  ⟨⟨1493,1494,[1448, 1449, 1451, 1452, 1453, 1454, 1492, 1475, 1476, 1477, 1493],[1456, 1457, 1479, 1480, 1494]⟩,⟨1492,1513,[1448, 1449, 1451, 1452, 1453, 1454, 1492],[1504, 1505, 1506, 1507, 1456, 1457, 1508, 1509, 1510, 154, 155, 1511, 1512, 1513]⟩,1492,[1448, 1449, 1451, 1452, 1453, 1454, 1492],[1514, 1515, 1516, 1495, 1517, 1518, 1519, 1420, 1520]⟩
theorem pieces3_05_0 : testA (routeAt 3 5).left pieces3_05.left = true := by decide +kernel
theorem pieces3_05_1 : testB (routeAt 3 5).left pieces3_05.left = true := by decide +kernel
theorem pieces3_05_2 : testA (routeAt 3 5).right pieces3_05.right = true := by decide +kernel
theorem pieces3_05_3 : testB (routeAt 3 5).right pieces3_05.right = true := by decide +kernel
theorem pieces3_05_4 : testPre (routeAt 3 5) pieces3_05 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 5 = (1517, 1520) := by
  have hr : AK3.FactorLower.Shortlist.roots3[5]? = some (291, 294) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 5) pieces3_05.left.last pieces3_05.right.last pieces3_05.prefixResult pieces3_05.coreReceipt ==
    some ((1517, 1520),[])) = true := by decide +kernel

theorem pieces3_05_5 : testCoreAt 3 5 pieces3_05 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_05 (rev : ReverseAll) : idRow lowIds (routeAt 3 5) = archivedAt 3 5 :=
  all_pieces_sound rev 3 5 pieces3_05 pieces3_05_0 pieces3_05_1 pieces3_05_2 pieces3_05_3 pieces3_05_4 pieces3_05_5
#print axioms proof3_05
end AK3.FactorBridge
