import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_07 : RowPieces :=
  ⟨⟨1554,1557,[1529, 1530, 1531, 1532, 1533, 1534, 1535, 1551, 1552, 1553, 1554],[1463, 1464, 1555, 1556, 1557]⟩,⟨1569,1596,[1529, 1530, 1531, 1532, 1533, 1534, 1535, 1569],[1587, 1588, 1589, 1590, 1463, 1464, 1591, 1592, 1593, 1257, 1258, 1594, 1595, 1596]⟩,1535,[1529, 1530, 1531, 1532, 1533, 1534, 1535],[1597, 1598, 1599, 1568, 1600, 1601, 1602, 1502, 1603]⟩
theorem pieces3_07_0 : testA (routeAt 3 7).left pieces3_07.left = true := by decide +kernel
theorem pieces3_07_1 : testB (routeAt 3 7).left pieces3_07.left = true := by decide +kernel
theorem pieces3_07_2 : testA (routeAt 3 7).right pieces3_07.right = true := by decide +kernel
theorem pieces3_07_3 : testB (routeAt 3 7).right pieces3_07.right = true := by decide +kernel
theorem pieces3_07_4 : testPre (routeAt 3 7) pieces3_07 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 7 = (1600, 1603) := by
  have hr : AK3.FactorLower.Shortlist.roots3[7]? = some (376, 379) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 7) pieces3_07.left.last pieces3_07.right.last pieces3_07.prefixResult pieces3_07.coreReceipt ==
    some ((1600, 1603),[])) = true := by decide +kernel

theorem pieces3_07_5 : testCoreAt 3 7 pieces3_07 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_07 (rev : ReverseAll) : idRow lowIds (routeAt 3 7) = archivedAt 3 7 :=
  all_pieces_sound rev 3 7 pieces3_07 pieces3_07_0 pieces3_07_1 pieces3_07_2 pieces3_07_3 pieces3_07_4 pieces3_07_5
#print axioms proof3_07
end AK3.FactorBridge
