import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_13 : RowPieces :=
  ⟨⟨1763,1764,[1742, 1743, 1744, 1745, 1746, 1747, 1748, 1760, 1761, 1762, 1763],[1334, 1335, 1445, 1446, 1764]⟩,⟨1776,1797,[1742, 1743, 1744, 1745, 1746, 1747, 1748, 1776],[1790, 1791, 1792, 1793, 1334, 1335, 1794, 1795, 1796, 1456, 1457, 1508, 1509, 1797]⟩,1748,[1742, 1743, 1744, 1745, 1746, 1747, 1748],[1798, 1799, 1800, 1775, 1801, 1802, 1803, 1719, 1804]⟩
theorem pieces3_13_0 : testA (routeAt 3 13).left pieces3_13.left = true := by decide +kernel
theorem pieces3_13_1 : testB (routeAt 3 13).left pieces3_13.left = true := by decide +kernel
theorem pieces3_13_2 : testA (routeAt 3 13).right pieces3_13.right = true := by decide +kernel
theorem pieces3_13_3 : testB (routeAt 3 13).right pieces3_13.right = true := by decide +kernel
theorem pieces3_13_4 : testPre (routeAt 3 13) pieces3_13 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 13 = (1801, 1804) := by
  have hr : AK3.FactorLower.Shortlist.roots3[13]? = some (581, 584) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 13) pieces3_13.left.last pieces3_13.right.last pieces3_13.prefixResult pieces3_13.coreReceipt ==
    some ((1801, 1804),[])) = true := by decide +kernel

theorem pieces3_13_5 : testCoreAt 3 13 pieces3_13 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_13 (rev : ReverseAll) : idRow lowIds (routeAt 3 13) = archivedAt 3 13 :=
  all_pieces_sound rev 3 13 pieces3_13 pieces3_13_0 pieces3_13_1 pieces3_13_2 pieces3_13_3 pieces3_13_4 pieces3_13_5
#print axioms proof3_13
end AK3.FactorBridge
