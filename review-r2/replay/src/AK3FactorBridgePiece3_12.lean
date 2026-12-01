import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_12 : RowPieces :=
  ⟨⟨1740,1741,[1721, 1736, 1737, 1323, 1324, 1738, 1739, 1740],[1373, 1374, 1386, 1387, 1741]⟩,⟨1748,1764,[1742, 1743, 1744, 1745, 1746, 1747, 1748],[1760, 1761, 1762, 1763, 1334, 1335, 1445, 1446, 1764]⟩,0,[],[1767, 1765, 1766, 1768, 1769, 1770, 1771, 1772, 1773, 1774]⟩
theorem pieces3_12_0 : testA (routeAt 3 12).left pieces3_12.left = true := by decide +kernel
theorem pieces3_12_1 : testB (routeAt 3 12).left pieces3_12.left = true := by decide +kernel
theorem pieces3_12_2 : testA (routeAt 3 12).right pieces3_12.right = true := by decide +kernel
theorem pieces3_12_3 : testB (routeAt 3 12).right pieces3_12.right = true := by decide +kernel
theorem pieces3_12_4 : testPre (routeAt 3 12) pieces3_12 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 12 = (1770, 1774) := by
  have hr : AK3.FactorLower.Shortlist.roots3[12]? = some (550, 554) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 12) pieces3_12.left.last pieces3_12.right.last pieces3_12.prefixResult pieces3_12.coreReceipt ==
    some ((1770, 1774),[])) = true := by decide +kernel

theorem pieces3_12_5 : testCoreAt 3 12 pieces3_12 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_12 (rev : ReverseAll) : idRow lowIds (routeAt 3 12) = archivedAt 3 12 :=
  all_pieces_sound rev 3 12 pieces3_12 pieces3_12_0 pieces3_12_1 pieces3_12_2 pieces3_12_3 pieces3_12_4 pieces3_12_5
#print axioms proof3_12
end AK3.FactorBridge
