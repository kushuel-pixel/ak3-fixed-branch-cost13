import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_04 : RowPieces :=
  ⟨⟨2105,2108,[2083, 2100, 2101, 2102, 2038, 2039, 2103, 2104, 2105],[2001, 2002, 2106, 2107, 2108]⟩,⟨2116,2140,[2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116],[2134, 2135, 2136, 2137, 194, 195, 2138, 2139, 2140]⟩,1,[],[2143, 2141, 2142, 2144, 2145, 2146, 2147, 2148, 2149, 2150]⟩
theorem pieces4_04_0 : testA (routeAt 4 4).left pieces4_04.left = true := by decide +kernel
theorem pieces4_04_1 : testB (routeAt 4 4).left pieces4_04.left = true := by decide +kernel
theorem pieces4_04_2 : testA (routeAt 4 4).right pieces4_04.right = true := by decide +kernel
theorem pieces4_04_3 : testB (routeAt 4 4).right pieces4_04.right = true := by decide +kernel
theorem pieces4_04_4 : testPre (routeAt 4 4) pieces4_04 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 4 = (2146, 2150) := by
  have hr : AK3.FactorLower.Shortlist.roots4[4]? = some (259, 263) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 4) pieces4_04.left.last pieces4_04.right.last pieces4_04.prefixResult pieces4_04.coreReceipt ==
    some ((2146, 2150),[])) = true := by decide +kernel

theorem pieces4_04_5 : testCoreAt 4 4 pieces4_04 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_04 (rev : ReverseAll) : idRow lowIds (routeAt 4 4) = archivedAt 4 4 :=
  all_pieces_sound rev 4 4 pieces4_04 pieces4_04_0 pieces4_04_1 pieces4_04_2 pieces4_04_3 pieces4_04_4 pieces4_04_5
#print axioms proof4_04
end AK3.FactorBridge
