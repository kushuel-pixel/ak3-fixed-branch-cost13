import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_12 : RowPieces :=
  ⟨⟨2393,2394,[2372, 2389, 2390, 192, 193, 2391, 2392, 2393],[2038, 2039, 2049, 2050, 2394]⟩,⟨2401,2417,[2395, 2396, 2397, 2398, 2399, 2400, 2401],[2413, 2414, 2415, 2416, 2001, 2002, 2106, 2107, 2417]⟩,0,[],[2420, 2418, 2419, 2421, 2422, 2423, 2424, 2425, 2426, 2427]⟩
theorem pieces4_12_0 : testA (routeAt 4 12).left pieces4_12.left = true := by decide +kernel
theorem pieces4_12_1 : testB (routeAt 4 12).left pieces4_12.left = true := by decide +kernel
theorem pieces4_12_2 : testA (routeAt 4 12).right pieces4_12.right = true := by decide +kernel
theorem pieces4_12_3 : testB (routeAt 4 12).right pieces4_12.right = true := by decide +kernel
theorem pieces4_12_4 : testPre (routeAt 4 12) pieces4_12 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 12 = (2423, 2427) := by
  have hr : AK3.FactorLower.Shortlist.roots4[12]? = some (556, 560) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 12) pieces4_12.left.last pieces4_12.right.last pieces4_12.prefixResult pieces4_12.coreReceipt ==
    some ((2423, 2427),[])) = true := by decide +kernel

theorem pieces4_12_5 : testCoreAt 4 12 pieces4_12 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_12 (rev : ReverseAll) : idRow lowIds (routeAt 4 12) = archivedAt 4 12 :=
  all_pieces_sound rev 4 12 pieces4_12 pieces4_12_0 pieces4_12_1 pieces4_12_2 pieces4_12_3 pieces4_12_4 pieces4_12_5
#print axioms proof4_12
end AK3.FactorBridge
