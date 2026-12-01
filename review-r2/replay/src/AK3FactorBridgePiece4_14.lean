import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_14 : RowPieces :=
  ⟨⟨2465,2466,[2443, 2460, 2461, 2462, 2001, 2002, 2463, 2464, 2465],[194, 195, 2138, 2139, 2466]⟩,⟨2469,2477,[2467, 2468, 2469],[2473, 2474, 2475, 2476, 659, 660, 661, 662, 2477]⟩,16,[],[2480, 2478, 2479, 2481, 2482, 2483, 2484, 2485, 2486, 2487]⟩
theorem pieces4_14_0 : testA (routeAt 4 14).left pieces4_14.left = true := by decide +kernel
theorem pieces4_14_1 : testB (routeAt 4 14).left pieces4_14.left = true := by decide +kernel
theorem pieces4_14_2 : testA (routeAt 4 14).right pieces4_14.right = true := by decide +kernel
theorem pieces4_14_3 : testB (routeAt 4 14).right pieces4_14.right = true := by decide +kernel
theorem pieces4_14_4 : testPre (routeAt 4 14) pieces4_14 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 14 = (2483, 2487) := by
  have hr : AK3.FactorLower.Shortlist.roots4[14]? = some (616, 620) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 14) pieces4_14.left.last pieces4_14.right.last pieces4_14.prefixResult pieces4_14.coreReceipt ==
    some ((2483, 2487),[])) = true := by decide +kernel

theorem pieces4_14_5 : testCoreAt 4 14 pieces4_14 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_14 (rev : ReverseAll) : idRow lowIds (routeAt 4 14) = archivedAt 4 14 :=
  all_pieces_sound rev 4 14 pieces4_14 pieces4_14_0 pieces4_14_1 pieces4_14_2 pieces4_14_3 pieces4_14_4 pieces4_14_5
#print axioms proof4_14
end AK3.FactorBridge
