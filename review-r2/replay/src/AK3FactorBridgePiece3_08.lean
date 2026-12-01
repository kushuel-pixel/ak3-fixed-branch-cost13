import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_08 : RowPieces :=
  ⟨⟨1609,1612,[1587, 1604, 1605, 1606, 1463, 1464, 1607, 1608, 1609],[1257, 1258, 1610, 1611, 1612]⟩,⟨1615,1625,[1613, 1614, 1615],[1621, 1622, 1623, 1624, 1259, 1260, 1275, 1276, 1625]⟩,36,[],[1628, 1626, 1627, 1629, 1630, 1631, 1632, 1633, 1634, 1635]⟩
theorem pieces3_08_0 : testA (routeAt 3 8).left pieces3_08.left = true := by decide +kernel
theorem pieces3_08_1 : testB (routeAt 3 8).left pieces3_08.left = true := by decide +kernel
theorem pieces3_08_2 : testA (routeAt 3 8).right pieces3_08.right = true := by decide +kernel
theorem pieces3_08_3 : testB (routeAt 3 8).right pieces3_08.right = true := by decide +kernel
theorem pieces3_08_4 : testPre (routeAt 3 8) pieces3_08 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 8 = (1631, 1635) := by
  have hr : AK3.FactorLower.Shortlist.roots3[8]? = some (407, 411) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 8) pieces3_08.left.last pieces3_08.right.last pieces3_08.prefixResult pieces3_08.coreReceipt ==
    some ((1631, 1635),[])) = true := by decide +kernel

theorem pieces3_08_5 : testCoreAt 3 8 pieces3_08 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_08 (rev : ReverseAll) : idRow lowIds (routeAt 3 8) = archivedAt 3 8 :=
  all_pieces_sound rev 3 8 pieces3_08 pieces3_08_0 pieces3_08_1 pieces3_08_2 pieces3_08_3 pieces3_08_4 pieces3_08_5
#print axioms proof3_08
end AK3.FactorBridge
