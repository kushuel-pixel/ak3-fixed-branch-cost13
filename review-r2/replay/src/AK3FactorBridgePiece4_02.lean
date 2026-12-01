import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_02 : RowPieces :=
  ⟨⟨2031,2034,[2011, 2028, 2029, 2030, 779, 780, 781, 782, 2031],[192, 193, 2032, 2033, 2034]⟩,⟨2037,2051,[2035, 2036, 2037],[2045, 2046, 2047, 2048, 2038, 2039, 2049, 2050, 2051]⟩,44,[],[2054, 2052, 2053, 2055, 2056, 2057, 2058, 2059, 2060, 2061]⟩
theorem pieces4_02_0 : testA (routeAt 4 2).left pieces4_02.left = true := by decide +kernel
theorem pieces4_02_1 : testB (routeAt 4 2).left pieces4_02.left = true := by decide +kernel
theorem pieces4_02_2 : testA (routeAt 4 2).right pieces4_02.right = true := by decide +kernel
theorem pieces4_02_3 : testB (routeAt 4 2).right pieces4_02.right = true := by decide +kernel
theorem pieces4_02_4 : testPre (routeAt 4 2) pieces4_02 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 2 = (2057, 2061) := by
  have hr : AK3.FactorLower.Shortlist.roots4[2]? = some (159, 163) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 2) pieces4_02.left.last pieces4_02.right.last pieces4_02.prefixResult pieces4_02.coreReceipt ==
    some ((2057, 2061),[])) = true := by decide +kernel

theorem pieces4_02_5 : testCoreAt 4 2 pieces4_02 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_02 (rev : ReverseAll) : idRow lowIds (routeAt 4 2) = archivedAt 4 2 :=
  all_pieces_sound rev 4 2 pieces4_02 pieces4_02_0 pieces4_02_1 pieces4_02_2 pieces4_02_3 pieces4_02_4 pieces4_02_5
#print axioms proof4_02
end AK3.FactorBridge
