import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_07 : RowPieces :=
  ⟨⟨2207,2210,[2184, 2185, 2186, 2187, 2188, 2189, 2190, 2204, 2205, 2206, 2207],[2122, 2123, 2208, 2209, 2210]⟩,⟨2222,2249,[2184, 2185, 2186, 2187, 2188, 2189, 2190, 2222],[2240, 2241, 2242, 2243, 2122, 2123, 2244, 2245, 2246, 1928, 1929, 2247, 2248, 2249]⟩,2190,[2184, 2185, 2186, 2187, 2188, 2189, 2190],[2250, 2251, 2252, 2221, 2253, 2254, 2255, 2159, 2256]⟩
theorem pieces4_07_0 : testA (routeAt 4 7).left pieces4_07.left = true := by decide +kernel
theorem pieces4_07_1 : testB (routeAt 4 7).left pieces4_07.left = true := by decide +kernel
theorem pieces4_07_2 : testA (routeAt 4 7).right pieces4_07.right = true := by decide +kernel
theorem pieces4_07_3 : testB (routeAt 4 7).right pieces4_07.right = true := by decide +kernel
theorem pieces4_07_4 : testPre (routeAt 4 7) pieces4_07 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 7 = (2253, 2256) := by
  have hr : AK3.FactorLower.Shortlist.roots4[7]? = some (383, 386) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 7) pieces4_07.left.last pieces4_07.right.last pieces4_07.prefixResult pieces4_07.coreReceipt ==
    some ((2253, 2256),[])) = true := by decide +kernel

theorem pieces4_07_5 : testCoreAt 4 7 pieces4_07 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_07 (rev : ReverseAll) : idRow lowIds (routeAt 4 7) = archivedAt 4 7 :=
  all_pieces_sound rev 4 7 pieces4_07 pieces4_07_0 pieces4_07_1 pieces4_07_2 pieces4_07_3 pieces4_07_4 pieces4_07_5
#print axioms proof4_07
end AK3.FactorBridge
