import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_09 : RowPieces :=
  ⟨⟨2287,2288,[2266, 2267, 2272, 2273, 2274, 2287],[1930, 1931, 1946, 1947, 2288]⟩,⟨2290,2313,[2266, 2267, 2290],[2304, 2305, 2306, 2307, 1930, 1931, 2308, 2309, 2310, 779, 780, 2311, 2312, 2313]⟩,2267,[2266, 2267],[2314, 2315, 2316, 2289, 2317, 2318, 2319, 2238, 2320]⟩
theorem pieces4_09_0 : testA (routeAt 4 9).left pieces4_09.left = true := by decide +kernel
theorem pieces4_09_1 : testB (routeAt 4 9).left pieces4_09.left = true := by decide +kernel
theorem pieces4_09_2 : testA (routeAt 4 9).right pieces4_09.right = true := by decide +kernel
theorem pieces4_09_3 : testB (routeAt 4 9).right pieces4_09.right = true := by decide +kernel
theorem pieces4_09_4 : testPre (routeAt 4 9) pieces4_09 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 9 = (2317, 2320) := by
  have hr : AK3.FactorLower.Shortlist.roots4[9]? = some (448, 451) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 9) pieces4_09.left.last pieces4_09.right.last pieces4_09.prefixResult pieces4_09.coreReceipt ==
    some ((2317, 2320),[])) = true := by decide +kernel

theorem pieces4_09_5 : testCoreAt 4 9 pieces4_09 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_09 (rev : ReverseAll) : idRow lowIds (routeAt 4 9) = archivedAt 4 9 :=
  all_pieces_sound rev 4 9 pieces4_09 pieces4_09_0 pieces4_09_1 pieces4_09_2 pieces4_09_3 pieces4_09_4 pieces4_09_5
#print axioms proof4_09
end AK3.FactorBridge
