import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_01 : RowPieces :=
  ⟨⟨632,635,[603, 604, 605, 606, 607, 608, 609, 629, 630, 631, 632],[610, 611, 633, 634, 635]⟩,⟨647,678,[603, 604, 605, 606, 607, 608, 609, 647],[669, 670, 671, 672, 610, 611, 673, 674, 675, 648, 649, 676, 677, 678]⟩,609,[603, 604, 605, 606, 607, 608, 609],[679, 680, 681, 646, 682, 683, 684, 592, 685]⟩
theorem pieces2_01_0 : testA (routeAt 2 1).left pieces2_01.left = true := by decide +kernel
theorem pieces2_01_1 : testB (routeAt 2 1).left pieces2_01.left = true := by decide +kernel
theorem pieces2_01_2 : testA (routeAt 2 1).right pieces2_01.right = true := by decide +kernel
theorem pieces2_01_3 : testB (routeAt 2 1).right pieces2_01.right = true := by decide +kernel
theorem pieces2_01_4 : testPre (routeAt 2 1) pieces2_01 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 1 = (682, 685) := by
  have hr : AK3.FactorLower.Shortlist.roots2[1]? = some (120, 123) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 1) pieces2_01.left.last pieces2_01.right.last pieces2_01.prefixResult pieces2_01.coreReceipt ==
    some ((682, 685),[])) = true := by decide +kernel

theorem pieces2_01_5 : testCoreAt 2 1 pieces2_01 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_01 (rev : ReverseAll) : idRow lowIds (routeAt 2 1) = archivedAt 2 1 :=
  all_pieces_sound rev 2 1 pieces2_01 pieces2_01_0 pieces2_01_1 pieces2_01_2 pieces2_01_3 pieces2_01_4 pieces2_01_5
#print axioms proof2_01
end AK3.FactorBridge
