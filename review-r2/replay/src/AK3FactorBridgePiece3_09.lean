import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_09 : RowPieces :=
  ⟨⟨1636,1637,[1613, 1614, 1621, 1622, 1623, 1636],[1259, 1260, 1275, 1276, 1637]⟩,⟨1639,1662,[1613, 1614, 1639],[1653, 1654, 1655, 1656, 1259, 1260, 1657, 1658, 1659, 1285, 1286, 1660, 1661, 1662]⟩,1614,[1613, 1614],[1663, 1664, 1665, 1638, 1666, 1667, 1668, 1585, 1669]⟩
theorem pieces3_09_0 : testA (routeAt 3 9).left pieces3_09.left = true := by decide +kernel
theorem pieces3_09_1 : testB (routeAt 3 9).left pieces3_09.left = true := by decide +kernel
theorem pieces3_09_2 : testA (routeAt 3 9).right pieces3_09.right = true := by decide +kernel
theorem pieces3_09_3 : testB (routeAt 3 9).right pieces3_09.right = true := by decide +kernel
theorem pieces3_09_4 : testPre (routeAt 3 9) pieces3_09 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 9 = (1666, 1669) := by
  have hr : AK3.FactorLower.Shortlist.roots3[9]? = some (446, 449) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 9) pieces3_09.left.last pieces3_09.right.last pieces3_09.prefixResult pieces3_09.coreReceipt ==
    some ((1666, 1669),[])) = true := by decide +kernel

theorem pieces3_09_5 : testCoreAt 3 9 pieces3_09 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_09 (rev : ReverseAll) : idRow lowIds (routeAt 3 9) = archivedAt 3 9 :=
  all_pieces_sound rev 3 9 pieces3_09 pieces3_09_0 pieces3_09_1 pieces3_09_2 pieces3_09_3 pieces3_09_4 pieces3_09_5
#print axioms proof3_09
end AK3.FactorBridge
