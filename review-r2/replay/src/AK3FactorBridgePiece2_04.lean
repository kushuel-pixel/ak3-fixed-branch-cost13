import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_04 : RowPieces :=
  ⟨⟨767,770,[745, 762, 763, 764, 698, 699, 765, 766, 767],[659, 660, 768, 769, 770]⟩,⟨778,804,[771, 772, 773, 774, 775, 776, 777, 778],[798, 799, 800, 801, 779, 780, 802, 803, 804]⟩,48,[],[807, 805, 806, 808, 809, 810, 811, 812, 813, 814]⟩
theorem pieces2_04_0 : testA (routeAt 2 4).left pieces2_04.left = true := by decide +kernel
theorem pieces2_04_1 : testB (routeAt 2 4).left pieces2_04.left = true := by decide +kernel
theorem pieces2_04_2 : testA (routeAt 2 4).right pieces2_04.right = true := by decide +kernel
theorem pieces2_04_3 : testB (routeAt 2 4).right pieces2_04.right = true := by decide +kernel
theorem pieces2_04_4 : testPre (routeAt 2 4) pieces2_04 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 4 = (810, 814) := by
  have hr : AK3.FactorLower.Shortlist.roots2[4]? = some (265, 269) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 4) pieces2_04.left.last pieces2_04.right.last pieces2_04.prefixResult pieces2_04.coreReceipt ==
    some ((810, 814),[])) = true := by decide +kernel

theorem pieces2_04_5 : testCoreAt 2 4 pieces2_04 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_04 (rev : ReverseAll) : idRow lowIds (routeAt 2 4) = archivedAt 2 4 :=
  all_pieces_sound rev 2 4 pieces2_04 pieces2_04_0 pieces2_04_1 pieces2_04_2 pieces2_04_3 pieces2_04_4 pieces2_04_5
#print axioms proof2_04
end AK3.FactorBridge
