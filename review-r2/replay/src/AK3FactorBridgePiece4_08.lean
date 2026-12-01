import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_08 : RowPieces :=
  ⟨⟨2262,2265,[2240, 2257, 2258, 2259, 2122, 2123, 2260, 2261, 2262],[1928, 1929, 2263, 2264, 2265]⟩,⟨2268,2276,[2266, 2267, 2268],[2272, 2273, 2274, 2275, 1930, 1931, 1946, 1947, 2276]⟩,42,[],[2279, 2277, 2278, 2280, 2281, 2282, 2283, 2284, 2285, 2286]⟩
theorem pieces4_08_0 : testA (routeAt 4 8).left pieces4_08.left = true := by decide +kernel
theorem pieces4_08_1 : testB (routeAt 4 8).left pieces4_08.left = true := by decide +kernel
theorem pieces4_08_2 : testA (routeAt 4 8).right pieces4_08.right = true := by decide +kernel
theorem pieces4_08_3 : testB (routeAt 4 8).right pieces4_08.right = true := by decide +kernel
theorem pieces4_08_4 : testPre (routeAt 4 8) pieces4_08 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 8 = (2282, 2286) := by
  have hr : AK3.FactorLower.Shortlist.roots4[8]? = some (412, 416) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 8) pieces4_08.left.last pieces4_08.right.last pieces4_08.prefixResult pieces4_08.coreReceipt ==
    some ((2282, 2286),[])) = true := by decide +kernel

theorem pieces4_08_5 : testCoreAt 4 8 pieces4_08 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_08 (rev : ReverseAll) : idRow lowIds (routeAt 4 8) = archivedAt 4 8 :=
  all_pieces_sound rev 4 8 pieces4_08 pieces4_08_0 pieces4_08_1 pieces4_08_2 pieces4_08_3 pieces4_08_4 pieces4_08_5
#print axioms proof4_08
end AK3.FactorBridge
