import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_14 : RowPieces :=
  ⟨⟨1810,1811,[1790, 1805, 1806, 1807, 1334, 1335, 1808, 1809, 1810],[1456, 1457, 1479, 1480, 1811]⟩,⟨1814,1824,[1812, 1813, 1814],[1820, 1821, 1822, 1823, 154, 155, 1526, 1527, 1824]⟩,31,[],[1827, 1825, 1826, 1828, 1829, 1830, 1831, 1832, 1833, 1834]⟩
theorem pieces3_14_0 : testA (routeAt 3 14).left pieces3_14.left = true := by decide +kernel
theorem pieces3_14_1 : testB (routeAt 3 14).left pieces3_14.left = true := by decide +kernel
theorem pieces3_14_2 : testA (routeAt 3 14).right pieces3_14.right = true := by decide +kernel
theorem pieces3_14_3 : testB (routeAt 3 14).right pieces3_14.right = true := by decide +kernel
theorem pieces3_14_4 : testPre (routeAt 3 14) pieces3_14 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 14 = (1830, 1834) := by
  have hr : AK3.FactorLower.Shortlist.roots3[14]? = some (610, 614) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 14) pieces3_14.left.last pieces3_14.right.last pieces3_14.prefixResult pieces3_14.coreReceipt ==
    some ((1830, 1834),[])) = true := by decide +kernel

theorem pieces3_14_5 : testCoreAt 3 14 pieces3_14 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_14 (rev : ReverseAll) : idRow lowIds (routeAt 3 14) = archivedAt 3 14 :=
  all_pieces_sound rev 3 14 pieces3_14 pieces3_14_0 pieces3_14_1 pieces3_14_2 pieces3_14_3 pieces3_14_4 pieces3_14_5
#print axioms proof3_14
end AK3.FactorBridge
