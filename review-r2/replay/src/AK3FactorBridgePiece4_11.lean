import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_11 : RowPieces :=
  ⟨⟨2363,2364,[2328, 2329, 2331, 2332, 2333, 2334, 2362, 2347, 2348, 2349, 2363],[192, 193, 2032, 2033, 2364]⟩,⟨2362,2381,[2328, 2329, 2331, 2332, 2333, 2334, 2362],[2372, 2373, 2374, 2375, 192, 193, 2376, 2377, 2378, 2038, 2039, 2379, 2380, 2381]⟩,2362,[2328, 2329, 2331, 2332, 2333, 2334, 2362],[2382, 2383, 2384, 2365, 2385, 2386, 2387, 2302, 2388]⟩
theorem pieces4_11_0 : testA (routeAt 4 11).left pieces4_11.left = true := by decide +kernel
theorem pieces4_11_1 : testB (routeAt 4 11).left pieces4_11.left = true := by decide +kernel
theorem pieces4_11_2 : testA (routeAt 4 11).right pieces4_11.right = true := by decide +kernel
theorem pieces4_11_3 : testB (routeAt 4 11).right pieces4_11.right = true := by decide +kernel
theorem pieces4_11_4 : testPre (routeAt 4 11) pieces4_11 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 11 = (2385, 2388) := by
  have hr : AK3.FactorLower.Shortlist.roots4[11]? = some (518, 521) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 11) pieces4_11.left.last pieces4_11.right.last pieces4_11.prefixResult pieces4_11.coreReceipt ==
    some ((2385, 2388),[])) = true := by decide +kernel

theorem pieces4_11_5 : testCoreAt 4 11 pieces4_11 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_11 (rev : ReverseAll) : idRow lowIds (routeAt 4 11) = archivedAt 4 11 :=
  all_pieces_sound rev 4 11 pieces4_11 pieces4_11_0 pieces4_11_1 pieces4_11_2 pieces4_11_3 pieces4_11_4 pieces4_11_5
#print axioms proof4_11
end AK3.FactorBridge
