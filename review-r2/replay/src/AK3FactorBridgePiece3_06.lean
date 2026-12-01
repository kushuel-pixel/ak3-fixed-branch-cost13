import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_06 : RowPieces :=
  ⟨⟨1525,1528,[1504, 1521, 1522, 1456, 1457, 1523, 1524, 1525],[154, 155, 1526, 1527, 1528]⟩,⟨1535,1557,[1529, 1530, 1531, 1532, 1533, 1534, 1535],[1551, 1552, 1553, 1554, 1463, 1464, 1555, 1556, 1557]⟩,0,[],[1560, 1558, 1559, 1561, 1562, 1563, 1564, 1565, 1566, 1567]⟩
theorem pieces3_06_0 : testA (routeAt 3 6).left pieces3_06.left = true := by decide +kernel
theorem pieces3_06_1 : testB (routeAt 3 6).left pieces3_06.left = true := by decide +kernel
theorem pieces3_06_2 : testA (routeAt 3 6).right pieces3_06.right = true := by decide +kernel
theorem pieces3_06_3 : testB (routeAt 3 6).right pieces3_06.right = true := by decide +kernel
theorem pieces3_06_4 : testPre (routeAt 3 6) pieces3_06 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 6 = (1563, 1567) := by
  have hr : AK3.FactorLower.Shortlist.roots3[6]? = some (339, 343) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 6) pieces3_06.left.last pieces3_06.right.last pieces3_06.prefixResult pieces3_06.coreReceipt ==
    some ((1563, 1567),[])) = true := by decide +kernel

theorem pieces3_06_5 : testCoreAt 3 6 pieces3_06 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_06 (rev : ReverseAll) : idRow lowIds (routeAt 3 6) = archivedAt 3 6 :=
  all_pieces_sound rev 3 6 pieces3_06 pieces3_06_0 pieces3_06_1 pieces3_06_2 pieces3_06_3 pieces3_06_4 pieces3_06_5
#print axioms proof3_06
end AK3.FactorBridge
