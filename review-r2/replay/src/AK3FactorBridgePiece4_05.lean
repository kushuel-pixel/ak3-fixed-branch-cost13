import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_05 : RowPieces :=
  ⟨⟨2152,2153,[2109, 2110, 2112, 2113, 2114, 2115, 2151, 2134, 2135, 2136, 2152],[194, 195, 2138, 2139, 2153]⟩,⟨2151,2170,[2109, 2110, 2112, 2113, 2114, 2115, 2151],[2161, 2162, 2163, 2164, 194, 195, 2165, 2166, 2167, 659, 660, 2168, 2169, 2170]⟩,2151,[2109, 2110, 2112, 2113, 2114, 2115, 2151],[2171, 2172, 2173, 2154, 2174, 2175, 2176, 2081, 2177]⟩
theorem pieces4_05_0 : testA (routeAt 4 5).left pieces4_05.left = true := by decide +kernel
theorem pieces4_05_1 : testB (routeAt 4 5).left pieces4_05.left = true := by decide +kernel
theorem pieces4_05_2 : testA (routeAt 4 5).right pieces4_05.right = true := by decide +kernel
theorem pieces4_05_3 : testB (routeAt 4 5).right pieces4_05.right = true := by decide +kernel
theorem pieces4_05_4 : testPre (routeAt 4 5) pieces4_05 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 5 = (2174, 2177) := by
  have hr : AK3.FactorLower.Shortlist.roots4[5]? = some (296, 299) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 5) pieces4_05.left.last pieces4_05.right.last pieces4_05.prefixResult pieces4_05.coreReceipt ==
    some ((2174, 2177),[])) = true := by decide +kernel

theorem pieces4_05_5 : testCoreAt 4 5 pieces4_05 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_05 (rev : ReverseAll) : idRow lowIds (routeAt 4 5) = archivedAt 4 5 :=
  all_pieces_sound rev 4 5 pieces4_05 pieces4_05_0 pieces4_05_1 pieces4_05_2 pieces4_05_3 pieces4_05_4 pieces4_05_5
#print axioms proof4_05
end AK3.FactorBridge
