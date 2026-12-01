import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_11 : RowPieces :=
  ⟨⟨1712,1713,[1677, 1678, 1680, 1681, 1682, 1683, 1711, 1696, 1697, 1698, 1712],[1323, 1324, 1367, 1368, 1713]⟩,⟨1711,1728,[1677, 1678, 1680, 1681, 1682, 1683, 1711],[1721, 1722, 1723, 1724, 1323, 1324, 1351, 1352, 1725, 1373, 1374, 1726, 1727, 1728]⟩,1711,[1677, 1678, 1680, 1681, 1682, 1683, 1711],[1729, 1730, 1731, 1714, 1732, 1733, 1734, 1651, 1735]⟩
theorem pieces3_11_0 : testA (routeAt 3 11).left pieces3_11.left = true := by decide +kernel
theorem pieces3_11_1 : testB (routeAt 3 11).left pieces3_11.left = true := by decide +kernel
theorem pieces3_11_2 : testA (routeAt 3 11).right pieces3_11.right = true := by decide +kernel
theorem pieces3_11_3 : testB (routeAt 3 11).right pieces3_11.right = true := by decide +kernel
theorem pieces3_11_4 : testPre (routeAt 3 11) pieces3_11 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 11 = (1732, 1735) := by
  have hr : AK3.FactorLower.Shortlist.roots3[11]? = some (512, 515) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 11) pieces3_11.left.last pieces3_11.right.last pieces3_11.prefixResult pieces3_11.coreReceipt ==
    some ((1732, 1735),[])) = true := by decide +kernel

theorem pieces3_11_5 : testCoreAt 3 11 pieces3_11 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_11 (rev : ReverseAll) : idRow lowIds (routeAt 3 11) = archivedAt 3 11 :=
  all_pieces_sound rev 3 11 pieces3_11 pieces3_11_0 pieces3_11_1 pieces3_11_2 pieces3_11_3 pieces3_11_4 pieces3_11_5
#print axioms proof3_11
end AK3.FactorBridge
