import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_13 : RowPieces :=
  ⟨⟨2416,2417,[2395, 2396, 2397, 2398, 2399, 2400, 2401, 2413, 2414, 2415, 2416],[2001, 2002, 2106, 2107, 2417]⟩,⟨2429,2452,[2395, 2396, 2397, 2398, 2399, 2400, 2401, 2429],[2443, 2444, 2445, 2446, 2001, 2002, 2447, 2448, 2449, 194, 195, 2450, 2451, 2452]⟩,2401,[2395, 2396, 2397, 2398, 2399, 2400, 2401],[2453, 2454, 2455, 2428, 2456, 2457, 2458, 2370, 2459]⟩
theorem pieces4_13_0 : testA (routeAt 4 13).left pieces4_13.left = true := by decide +kernel
theorem pieces4_13_1 : testB (routeAt 4 13).left pieces4_13.left = true := by decide +kernel
theorem pieces4_13_2 : testA (routeAt 4 13).right pieces4_13.right = true := by decide +kernel
theorem pieces4_13_3 : testB (routeAt 4 13).right pieces4_13.right = true := by decide +kernel
theorem pieces4_13_4 : testPre (routeAt 4 13) pieces4_13 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 13 = (2456, 2459) := by
  have hr : AK3.FactorLower.Shortlist.roots4[13]? = some (589, 592) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 13) pieces4_13.left.last pieces4_13.right.last pieces4_13.prefixResult pieces4_13.coreReceipt ==
    some ((2456, 2459),[])) = true := by decide +kernel

theorem pieces4_13_5 : testCoreAt 4 13 pieces4_13 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_13 (rev : ReverseAll) : idRow lowIds (routeAt 4 13) = archivedAt 4 13 :=
  all_pieces_sound rev 4 13 pieces4_13 pieces4_13_0 pieces4_13_1 pieces4_13_2 pieces4_13_3 pieces4_13_4 pieces4_13_5
#print axioms proof4_13
end AK3.FactorBridge
