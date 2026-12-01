import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_02 : RowPieces :=
  ⟨⟨691,694,[669, 686, 687, 688, 610, 611, 689, 690, 691],[648, 649, 692, 693, 694]⟩,⟨697,713,[695, 696, 697],[707, 708, 709, 710, 698, 699, 711, 712, 713]⟩,24,[],[716, 714, 715, 717, 718, 719, 720, 721, 722, 723]⟩
theorem pieces2_02_0 : testA (routeAt 2 2).left pieces2_02.left = true := by decide +kernel
theorem pieces2_02_1 : testB (routeAt 2 2).left pieces2_02.left = true := by decide +kernel
theorem pieces2_02_2 : testA (routeAt 2 2).right pieces2_02.right = true := by decide +kernel
theorem pieces2_02_3 : testB (routeAt 2 2).right pieces2_02.right = true := by decide +kernel
theorem pieces2_02_4 : testPre (routeAt 2 2) pieces2_02 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 2 = (719, 723) := by
  have hr : AK3.FactorLower.Shortlist.roots2[2]? = some (164, 168) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 2) pieces2_02.left.last pieces2_02.right.last pieces2_02.prefixResult pieces2_02.coreReceipt ==
    some ((719, 723),[])) = true := by decide +kernel

theorem pieces2_02_5 : testCoreAt 2 2 pieces2_02 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_02 (rev : ReverseAll) : idRow lowIds (routeAt 2 2) = archivedAt 2 2 :=
  all_pieces_sound rev 2 2 pieces2_02 pieces2_02_0 pieces2_02_1 pieces2_02_2 pieces2_02_3 pieces2_02_4 pieces2_02_5
#print axioms proof2_02
end AK3.FactorBridge
