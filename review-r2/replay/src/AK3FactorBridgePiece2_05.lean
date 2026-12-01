import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_05 : RowPieces :=
  ⟨⟨816,817,[771, 772, 774, 775, 776, 777, 815, 798, 799, 800, 816],[779, 780, 802, 803, 817]⟩,⟨815,834,[771, 772, 774, 775, 776, 777, 815],[825, 826, 827, 828, 779, 780, 829, 830, 831, 121, 122, 832, 833, 834]⟩,815,[771, 772, 774, 775, 776, 777, 815],[835, 836, 837, 818, 838, 839, 840, 743, 841]⟩
theorem pieces2_05_0 : testA (routeAt 2 5).left pieces2_05.left = true := by decide +kernel
theorem pieces2_05_1 : testB (routeAt 2 5).left pieces2_05.left = true := by decide +kernel
theorem pieces2_05_2 : testA (routeAt 2 5).right pieces2_05.right = true := by decide +kernel
theorem pieces2_05_3 : testB (routeAt 2 5).right pieces2_05.right = true := by decide +kernel
theorem pieces2_05_4 : testPre (routeAt 2 5) pieces2_05 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 5 = (838, 841) := by
  have hr : AK3.FactorLower.Shortlist.roots2[5]? = some (298, 301) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 5) pieces2_05.left.last pieces2_05.right.last pieces2_05.prefixResult pieces2_05.coreReceipt ==
    some ((838, 841),[])) = true := by decide +kernel

theorem pieces2_05_5 : testCoreAt 2 5 pieces2_05 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_05 (rev : ReverseAll) : idRow lowIds (routeAt 2 5) = archivedAt 2 5 :=
  all_pieces_sound rev 2 5 pieces2_05 pieces2_05_0 pieces2_05_1 pieces2_05_2 pieces2_05_3 pieces2_05_4 pieces2_05_5
#print axioms proof2_05
end AK3.FactorBridge
