import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_03 : RowPieces :=
  ⟨⟨724,725,[695, 696, 707, 708, 709, 724],[698, 699, 711, 712, 725]⟩,⟨727,754,[695, 696, 727],[745, 746, 747, 748, 698, 699, 749, 750, 751, 659, 660, 752, 753, 754]⟩,696,[695, 696],[755, 756, 757, 726, 758, 759, 760, 667, 761]⟩
theorem pieces2_03_0 : testA (routeAt 2 3).left pieces2_03.left = true := by decide +kernel
theorem pieces2_03_1 : testB (routeAt 2 3).left pieces2_03.left = true := by decide +kernel
theorem pieces2_03_2 : testA (routeAt 2 3).right pieces2_03.right = true := by decide +kernel
theorem pieces2_03_3 : testB (routeAt 2 3).right pieces2_03.right = true := by decide +kernel
theorem pieces2_03_4 : testPre (routeAt 2 3) pieces2_03 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 3 = (758, 761) := by
  have hr : AK3.FactorLower.Shortlist.roots2[3]? = some (209, 212) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 3) pieces2_03.left.last pieces2_03.right.last pieces2_03.prefixResult pieces2_03.coreReceipt ==
    some ((758, 761),[])) = true := by decide +kernel

theorem pieces2_03_5 : testCoreAt 2 3 pieces2_03 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_03 (rev : ReverseAll) : idRow lowIds (routeAt 2 3) = archivedAt 2 3 :=
  all_pieces_sound rev 2 3 pieces2_03 pieces2_03_0 pieces2_03_1 pieces2_03_2 pieces2_03_3 pieces2_03_4 pieces2_03_5
#print axioms proof2_03
end AK3.FactorBridge
