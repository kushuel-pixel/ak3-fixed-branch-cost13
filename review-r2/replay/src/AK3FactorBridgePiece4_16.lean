import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_16 : RowPieces :=
  ⟨⟨2525,2526,[2505, 2522, 2523, 2524, 659, 660, 768, 769, 2525],[2122, 2123, 2208, 2209, 2526]⟩,⟨2534,2550,[2527, 2528, 2529, 2530, 2531, 2532, 2533, 2534],[2546, 2547, 2548, 2549, 1928, 1929, 2263, 2264, 2550]⟩,39,[],[2553, 2551, 2552, 2554, 2555, 2556, 2557, 2558, 2559, 2560]⟩
theorem pieces4_16_0 : testA (routeAt 4 16).left pieces4_16.left = true := by decide +kernel
theorem pieces4_16_1 : testB (routeAt 4 16).left pieces4_16.left = true := by decide +kernel
theorem pieces4_16_2 : testA (routeAt 4 16).right pieces4_16.right = true := by decide +kernel
theorem pieces4_16_3 : testB (routeAt 4 16).right pieces4_16.right = true := by decide +kernel
theorem pieces4_16_4 : testPre (routeAt 4 16) pieces4_16 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 16 = (2556, 2560) := by
  have hr : AK3.FactorLower.Shortlist.roots4[16]? = some (692, 696) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 16) pieces4_16.left.last pieces4_16.right.last pieces4_16.prefixResult pieces4_16.coreReceipt ==
    some ((2556, 2560),[])) = true := by decide +kernel

theorem pieces4_16_5 : testCoreAt 4 16 pieces4_16 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_16 (rev : ReverseAll) : idRow lowIds (routeAt 4 16) = archivedAt 4 16 :=
  all_pieces_sound rev 4 16 pieces4_16 pieces4_16_0 pieces4_16_1 pieces4_16_2 pieces4_16_3 pieces4_16_4 pieces4_16_5
#print axioms proof4_16
end AK3.FactorBridge
