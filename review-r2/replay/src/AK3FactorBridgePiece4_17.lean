import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_17 : RowPieces :=
  ⟨⟨2562,2563,[2527, 2528, 2530, 2531, 2532, 2533, 2561, 2546, 2547, 2548, 2562],[1928, 1929, 2263, 2264, 2563]⟩,⟨2561,2573,[2527, 2528, 2530, 2531, 2532, 2533, 2561],[1940, 2565, 2566, 2567, 1928, 1929, 2568, 2569, 2570, 1930, 1931, 2571, 2572, 2573]⟩,2561,[2527, 2528, 2530, 2531, 2532, 2533, 2561],[2574, 2575, 2576, 2564, 2577, 2578, 2579, 2503, 2580]⟩
theorem pieces4_17_0 : testA (routeAt 4 17).left pieces4_17.left = true := by decide +kernel
theorem pieces4_17_1 : testB (routeAt 4 17).left pieces4_17.left = true := by decide +kernel
theorem pieces4_17_2 : testA (routeAt 4 17).right pieces4_17.right = true := by decide +kernel
theorem pieces4_17_3 : testB (routeAt 4 17).right pieces4_17.right = true := by decide +kernel
theorem pieces4_17_4 : testPre (routeAt 4 17) pieces4_17 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 17 = (2577, 2580) := by
  have hr : AK3.FactorLower.Shortlist.roots4[17]? = some (714, 717) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 17) pieces4_17.left.last pieces4_17.right.last pieces4_17.prefixResult pieces4_17.coreReceipt ==
    some ((2577, 2580),[])) = true := by decide +kernel

theorem pieces4_17_5 : testCoreAt 4 17 pieces4_17 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_17 (rev : ReverseAll) : idRow lowIds (routeAt 4 17) = archivedAt 4 17 :=
  all_pieces_sound rev 4 17 pieces4_17 pieces4_17_0 pieces4_17_1 pieces4_17_2 pieces4_17_3 pieces4_17_4 pieces4_17_5
#print axioms proof4_17
end AK3.FactorBridge
