import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_03 : RowPieces :=
  ⟨⟨2062,2063,[2035, 2036, 2045, 2046, 2047, 2062],[2038, 2039, 2049, 2050, 2063]⟩,⟨2065,2092,[2035, 2036, 2065],[2083, 2084, 2085, 2086, 2038, 2039, 2087, 2088, 2089, 2001, 2002, 2090, 2091, 2092]⟩,2036,[2035, 2036],[2093, 2094, 2095, 2064, 2096, 2097, 2098, 2009, 2099]⟩
theorem pieces4_03_0 : testA (routeAt 4 3).left pieces4_03.left = true := by decide +kernel
theorem pieces4_03_1 : testB (routeAt 4 3).left pieces4_03.left = true := by decide +kernel
theorem pieces4_03_2 : testA (routeAt 4 3).right pieces4_03.right = true := by decide +kernel
theorem pieces4_03_3 : testB (routeAt 4 3).right pieces4_03.right = true := by decide +kernel
theorem pieces4_03_4 : testPre (routeAt 4 3) pieces4_03 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 3 = (2096, 2099) := by
  have hr : AK3.FactorLower.Shortlist.roots4[3]? = some (203, 206) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 3) pieces4_03.left.last pieces4_03.right.last pieces4_03.prefixResult pieces4_03.coreReceipt ==
    some ((2096, 2099),[])) = true := by decide +kernel

theorem pieces4_03_5 : testCoreAt 4 3 pieces4_03 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_03 (rev : ReverseAll) : idRow lowIds (routeAt 4 3) = archivedAt 4 3 :=
  all_pieces_sound rev 4 3 pieces4_03 pieces4_03_0 pieces4_03_1 pieces4_03_2 pieces4_03_3 pieces4_03_4 pieces4_03_5
#print axioms proof4_03
end AK3.FactorBridge
