import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_06 : RowPieces :=
  ⟨⟨2182,2183,[2161, 2178, 2179, 194, 195, 2180, 2181, 2182],[659, 660, 661, 662, 2183]⟩,⟨2190,2210,[2184, 2185, 2186, 2187, 2188, 2189, 2190],[2204, 2205, 2206, 2207, 2122, 2123, 2208, 2209, 2210]⟩,0,[],[2213, 2211, 2212, 2214, 2215, 2216, 2217, 2218, 2219, 2220]⟩
theorem pieces4_06_0 : testA (routeAt 4 6).left pieces4_06.left = true := by decide +kernel
theorem pieces4_06_1 : testB (routeAt 4 6).left pieces4_06.left = true := by decide +kernel
theorem pieces4_06_2 : testA (routeAt 4 6).right pieces4_06.right = true := by decide +kernel
theorem pieces4_06_3 : testB (routeAt 4 6).right pieces4_06.right = true := by decide +kernel
theorem pieces4_06_4 : testPre (routeAt 4 6) pieces4_06 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 6 = (2216, 2220) := by
  have hr : AK3.FactorLower.Shortlist.roots4[6]? = some (345, 349) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 6) pieces4_06.left.last pieces4_06.right.last pieces4_06.prefixResult pieces4_06.coreReceipt ==
    some ((2216, 2220),[])) = true := by decide +kernel

theorem pieces4_06_5 : testCoreAt 4 6 pieces4_06 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_06 (rev : ReverseAll) : idRow lowIds (routeAt 4 6) = archivedAt 4 6 :=
  all_pieces_sound rev 4 6 pieces4_06 pieces4_06_0 pieces4_06_1 pieces4_06_2 pieces4_06_3 pieces4_06_4 pieces4_06_5
#print axioms proof4_06
end AK3.FactorBridge
