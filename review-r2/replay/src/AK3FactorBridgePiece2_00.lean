import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_00 : RowPieces :=
  ⟨⟨599,602,[594, 595, 596, 582, 583, 597, 598, 599],[584, 585, 600, 601, 602]⟩,⟨609,635,[603, 604, 605, 606, 607, 608, 609],[629, 630, 631, 632, 610, 611, 633, 634, 635]⟩,0,[],[638, 636, 637, 639, 640, 641, 642, 643, 644, 645]⟩
theorem pieces2_00_0 : testA (routeAt 2 0).left pieces2_00.left = true := by decide +kernel
theorem pieces2_00_1 : testB (routeAt 2 0).left pieces2_00.left = true := by decide +kernel
theorem pieces2_00_2 : testA (routeAt 2 0).right pieces2_00.right = true := by decide +kernel
theorem pieces2_00_3 : testB (routeAt 2 0).right pieces2_00.right = true := by decide +kernel
theorem pieces2_00_4 : testPre (routeAt 2 0) pieces2_00 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 0 = (641, 645) := by
  have hr : AK3.FactorLower.Shortlist.roots2[0]? = some (73, 77) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 0) pieces2_00.left.last pieces2_00.right.last pieces2_00.prefixResult pieces2_00.coreReceipt ==
    some ((641, 645),[])) = true := by decide +kernel

theorem pieces2_00_5 : testCoreAt 2 0 pieces2_00 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_00 (rev : ReverseAll) : idRow lowIds (routeAt 2 0) = archivedAt 2 0 :=
  all_pieces_sound rev 2 0 pieces2_00 pieces2_00_0 pieces2_00_1 pieces2_00_2 pieces2_00_3 pieces2_00_4 pieces2_00_5
#print axioms proof2_00
end AK3.FactorBridge
