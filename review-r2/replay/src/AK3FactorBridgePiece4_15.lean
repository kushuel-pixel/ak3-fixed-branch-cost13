import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_15 : RowPieces :=
  ⟨⟨2488,2489,[2467, 2468, 2473, 2474, 2475, 2488],[659, 660, 661, 662, 2489]⟩,⟨2491,2514,[2467, 2468, 2491],[2505, 2506, 2507, 2508, 659, 660, 2509, 2510, 2511, 2122, 2123, 2512, 2513, 2514]⟩,2468,[2467, 2468],[2515, 2516, 2517, 2490, 2518, 2519, 2520, 2441, 2521]⟩
theorem pieces4_15_0 : testA (routeAt 4 15).left pieces4_15.left = true := by decide +kernel
theorem pieces4_15_1 : testB (routeAt 4 15).left pieces4_15.left = true := by decide +kernel
theorem pieces4_15_2 : testA (routeAt 4 15).right pieces4_15.right = true := by decide +kernel
theorem pieces4_15_3 : testB (routeAt 4 15).right pieces4_15.right = true := by decide +kernel
theorem pieces4_15_4 : testPre (routeAt 4 15) pieces4_15 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 15 = (2518, 2521) := by
  have hr : AK3.FactorLower.Shortlist.roots4[15]? = some (651, 654) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 15) pieces4_15.left.last pieces4_15.right.last pieces4_15.prefixResult pieces4_15.coreReceipt ==
    some ((2518, 2521),[])) = true := by decide +kernel

theorem pieces4_15_5 : testCoreAt 4 15 pieces4_15 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_15 (rev : ReverseAll) : idRow lowIds (routeAt 4 15) = archivedAt 4 15 :=
  all_pieces_sound rev 4 15 pieces4_15 pieces4_15_0 pieces4_15_1 pieces4_15_2 pieces4_15_3 pieces4_15_4 pieces4_15_5
#print axioms proof4_15
end AK3.FactorBridge
