import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_10 : RowPieces :=
  ⟨⟨1675,1676,[1653, 1670, 1671, 1672, 1259, 1260, 1673, 1674, 1675],[1285, 1286, 1308, 1309, 1676]⟩,⟨1684,1700,[1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684],[1696, 1697, 1698, 1699, 1323, 1324, 1367, 1368, 1700]⟩,54,[],[1703, 1701, 1702, 1704, 1705, 1706, 1707, 1708, 1709, 1710]⟩
theorem pieces3_10_0 : testA (routeAt 3 10).left pieces3_10.left = true := by decide +kernel
theorem pieces3_10_1 : testB (routeAt 3 10).left pieces3_10.left = true := by decide +kernel
theorem pieces3_10_2 : testA (routeAt 3 10).right pieces3_10.right = true := by decide +kernel
theorem pieces3_10_3 : testB (routeAt 3 10).right pieces3_10.right = true := by decide +kernel
theorem pieces3_10_4 : testPre (routeAt 3 10) pieces3_10 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 10 = (1706, 1710) := by
  have hr : AK3.FactorLower.Shortlist.roots3[10]? = some (486, 490) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 10) pieces3_10.left.last pieces3_10.right.last pieces3_10.prefixResult pieces3_10.coreReceipt ==
    some ((1706, 1710),[])) = true := by decide +kernel

theorem pieces3_10_5 : testCoreAt 3 10 pieces3_10 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_10 (rev : ReverseAll) : idRow lowIds (routeAt 3 10) = archivedAt 3 10 :=
  all_pieces_sound rev 3 10 pieces3_10 pieces3_10_0 pieces3_10_1 pieces3_10_2 pieces3_10_3 pieces3_10_4 pieces3_10_5
#print axioms proof3_10
end AK3.FactorBridge
