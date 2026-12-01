import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces3_17 : RowPieces :=
  ⟨⟨1911,1912,[1876, 1877, 1879, 1880, 1881, 1882, 1910, 1895, 1896, 1897, 1911],[1257, 1258, 1610, 1611, 1912]⟩,⟨1910,1920,[1876, 1877, 1879, 1880, 1881, 1882, 1910],[1269, 1914, 1915, 1916, 1257, 1258, 1594, 1595, 1917, 1259, 1260, 1918, 1919, 1920]⟩,1910,[1876, 1877, 1879, 1880, 1881, 1882, 1910],[1921, 1922, 1923, 1913, 1924, 1925, 1926, 1850, 1927]⟩
theorem pieces3_17_0 : testA (routeAt 3 17).left pieces3_17.left = true := by decide +kernel
theorem pieces3_17_1 : testB (routeAt 3 17).left pieces3_17.left = true := by decide +kernel
theorem pieces3_17_2 : testA (routeAt 3 17).right pieces3_17.right = true := by decide +kernel
theorem pieces3_17_3 : testB (routeAt 3 17).right pieces3_17.right = true := by decide +kernel
theorem pieces3_17_4 : testPre (routeAt 3 17) pieces3_17 = true := by decide +kernel
private theorem archived_pair : archivedAt 3 17 = (1924, 1927) := by
  have hr : AK3.FactorLower.Shortlist.roots3[17]? = some (707, 710) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert3,Array.getElem?_append,Array.size_append,sz_oldIds3_0,sz_oldIds3_1,sz_oldIds3_2,sz_oldIds3_3,sz_oldIds3_4,sz_oldIds3_5,sz_oldIds3_6,sz_oldIds3_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 3 17) pieces3_17.left.last pieces3_17.right.last pieces3_17.prefixResult pieces3_17.coreReceipt ==
    some ((1924, 1927),[])) = true := by decide +kernel

theorem pieces3_17_5 : testCoreAt 3 17 pieces3_17 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof3_17 (rev : ReverseAll) : idRow lowIds (routeAt 3 17) = archivedAt 3 17 :=
  all_pieces_sound rev 3 17 pieces3_17 pieces3_17_0 pieces3_17_1 pieces3_17_2 pieces3_17_3 pieces3_17_4 pieces3_17_5
#print axioms proof3_17
end AK3.FactorBridge
