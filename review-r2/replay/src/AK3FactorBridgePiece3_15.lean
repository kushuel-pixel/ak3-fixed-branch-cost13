import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_15 : RowPieces :=
  ⟨⟨1835,1836,[1812, 1813, 1820, 1821, 1822, 1835],[154, 155, 1526, 1527, 1836]⟩,⟨1838,1861,[1812, 1813, 1838],[1852, 1853, 1854, 1855, 154, 155, 1856, 1857, 1858, 1463, 1464, 1859, 1860, 1861]⟩,1813,[1812, 1813],[1862, 1863, 1864, 1837, 1865, 1866, 1867, 1788, 1868]⟩
theorem pieces3_15_0 : testA (routeAt 3 15).left pieces3_15.left = true := by decide +kernel
theorem pieces3_15_1 : testB (routeAt 3 15).left pieces3_15.left = true := by decide +kernel
theorem pieces3_15_2 : testA (routeAt 3 15).right pieces3_15.right = true := by decide +kernel
theorem pieces3_15_3 : testB (routeAt 3 15).right pieces3_15.right = true := by decide +kernel
theorem pieces3_15_4 : testPre (routeAt 3 15) pieces3_15 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 15 = (1865, 1868) := by
  have hr : AK3.FactorLower.Shortlist.roots3[15]? = some (648, 651) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 15) pieces3_15.left.last pieces3_15.right.last pieces3_15.prefixResult pieces3_15.coreReceipt ==
    some ((1865, 1868),[])) = true := by decide +kernel

theorem pieces3_15_5 : testCoreAt 3 15 pieces3_15 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_15 (rev : ReverseAll) : idRow lowIds (routeAt 3 15) = archivedAt 3 15 :=
  all_pieces_sound rev 3 15 pieces3_15 pieces3_15_0 pieces3_15_1 pieces3_15_2 pieces3_15_3 pieces3_15_4 pieces3_15_5
#print axioms proof3_15
end AK3.FactorBridge
