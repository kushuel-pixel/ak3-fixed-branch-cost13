import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_10 : RowPieces :=
  ⟨⟨2326,2327,[2304, 2321, 2322, 2323, 1930, 1931, 2324, 2325, 2326],[779, 780, 1977, 1978, 2327]⟩,⟨2335,2351,[2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335],[2347, 2348, 2349, 2350, 192, 193, 2032, 2033, 2351]⟩,29,[],[2354, 2352, 2353, 2355, 2356, 2357, 2358, 2359, 2360, 2361]⟩
theorem pieces4_10_0 : testA (routeAt 4 10).left pieces4_10.left = true := by decide +kernel
theorem pieces4_10_1 : testB (routeAt 4 10).left pieces4_10.left = true := by decide +kernel
theorem pieces4_10_2 : testA (routeAt 4 10).right pieces4_10.right = true := by decide +kernel
theorem pieces4_10_3 : testB (routeAt 4 10).right pieces4_10.right = true := by decide +kernel
theorem pieces4_10_4 : testPre (routeAt 4 10) pieces4_10 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 10 = (2357, 2361) := by
  have hr : AK3.FactorLower.Shortlist.roots4[10]? = some (489, 493) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 10) pieces4_10.left.last pieces4_10.right.last pieces4_10.prefixResult pieces4_10.coreReceipt ==
    some ((2357, 2361),[])) = true := by decide +kernel

theorem pieces4_10_5 : testCoreAt 4 10 pieces4_10 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_10 (rev : ReverseAll) : idRow lowIds (routeAt 4 10) = archivedAt 4 10 :=
  all_pieces_sound rev 4 10 pieces4_10 pieces4_10_0 pieces4_10_1 pieces4_10_2 pieces4_10_3 pieces4_10_4 pieces4_10_5
#print axioms proof4_10
end AK3.FactorBridge
