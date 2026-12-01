import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_16 : RowPieces :=
  ⟨⟨1874,1875,[1852, 1869, 1870, 1871, 154, 155, 1872, 1873, 1874],[1463, 1464, 1555, 1556, 1875]⟩,⟨1883,1899,[1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883],[1895, 1896, 1897, 1898, 1257, 1258, 1610, 1611, 1899]⟩,21,[],[1902, 1900, 1901, 1903, 1904, 1905, 1906, 1907, 1908, 1909]⟩
theorem pieces3_16_0 : testA (routeAt 3 16).left pieces3_16.left = true := by decide +kernel
theorem pieces3_16_1 : testB (routeAt 3 16).left pieces3_16.left = true := by decide +kernel
theorem pieces3_16_2 : testA (routeAt 3 16).right pieces3_16.right = true := by decide +kernel
theorem pieces3_16_3 : testB (routeAt 3 16).right pieces3_16.right = true := by decide +kernel
theorem pieces3_16_4 : testPre (routeAt 3 16) pieces3_16 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 16 = (1905, 1909) := by
  have hr : AK3.FactorLower.Shortlist.roots3[16]? = some (688, 692) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 16) pieces3_16.left.last pieces3_16.right.last pieces3_16.prefixResult pieces3_16.coreReceipt ==
    some ((1905, 1909),[])) = true := by decide +kernel

theorem pieces3_16_5 : testCoreAt 3 16 pieces3_16 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_16 (rev : ReverseAll) : idRow lowIds (routeAt 3 16) = archivedAt 3 16 :=
  all_pieces_sound rev 3 16 pieces3_16 pieces3_16_0 pieces3_16_1 pieces3_16_2 pieces3_16_3 pieces3_16_4 pieces3_16_5
#print axioms proof3_16
end AK3.FactorBridge
