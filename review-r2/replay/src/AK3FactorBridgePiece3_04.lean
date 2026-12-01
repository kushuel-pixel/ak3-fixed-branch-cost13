import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_04 : RowPieces :=
  ⟨⟨1444,1447,[1422, 1439, 1440, 1441, 1373, 1374, 1442, 1443, 1444],[1334, 1335, 1445, 1446, 1447]⟩,⟨1455,1481,[1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455],[1475, 1476, 1477, 1478, 1456, 1457, 1479, 1480, 1481]⟩,17,[],[1484, 1482, 1483, 1485, 1486, 1487, 1488, 1489, 1490, 1491]⟩
theorem pieces3_04_0 : testA (routeAt 3 4).left pieces3_04.left = true := by decide +kernel
theorem pieces3_04_1 : testB (routeAt 3 4).left pieces3_04.left = true := by decide +kernel
theorem pieces3_04_2 : testA (routeAt 3 4).right pieces3_04.right = true := by decide +kernel
theorem pieces3_04_3 : testB (routeAt 3 4).right pieces3_04.right = true := by decide +kernel
theorem pieces3_04_4 : testPre (routeAt 3 4) pieces3_04 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 4 = (1487, 1491) := by
  have hr : AK3.FactorLower.Shortlist.roots3[4]? = some (257, 261) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 4) pieces3_04.left.last pieces3_04.right.last pieces3_04.prefixResult pieces3_04.coreReceipt ==
    some ((1487, 1491),[])) = true := by decide +kernel

theorem pieces3_04_5 : testCoreAt 3 4 pieces3_04 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_04 (rev : ReverseAll) : idRow lowIds (routeAt 3 4) = archivedAt 3 4 :=
  all_pieces_sound rev 3 4 pieces3_04 pieces3_04_0 pieces3_04_1 pieces3_04_2 pieces3_04_3 pieces3_04_4 pieces3_04_5
#print axioms proof3_04
end AK3.FactorBridge
