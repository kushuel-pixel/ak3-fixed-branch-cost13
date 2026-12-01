import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_06 : RowPieces :=
  ⟨⟨846,849,[825, 842, 843, 779, 780, 844, 845, 846],[121, 122, 847, 848, 849]⟩,⟨856,880,[850, 851, 852, 853, 854, 855, 856],[874, 875, 876, 877, 786, 787, 878, 879, 880]⟩,0,[],[883, 881, 882, 884, 885, 886, 887, 888, 889, 890]⟩
theorem pieces2_06_0 : testA (routeAt 2 6).left pieces2_06.left = true := by decide +kernel
theorem pieces2_06_1 : testB (routeAt 2 6).left pieces2_06.left = true := by decide +kernel
theorem pieces2_06_2 : testA (routeAt 2 6).right pieces2_06.right = true := by decide +kernel
theorem pieces2_06_3 : testB (routeAt 2 6).right pieces2_06.right = true := by decide +kernel
theorem pieces2_06_4 : testPre (routeAt 2 6) pieces2_06 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 6 = (886, 890) := by
  have hr : AK3.FactorLower.Shortlist.roots2[6]? = some (350, 354) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 6) pieces2_06.left.last pieces2_06.right.last pieces2_06.prefixResult pieces2_06.coreReceipt ==
    some ((886, 890),[])) = true := by decide +kernel

theorem pieces2_06_5 : testCoreAt 2 6 pieces2_06 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_06 (rev : ReverseAll) : idRow lowIds (routeAt 2 6) = archivedAt 2 6 :=
  all_pieces_sound rev 2 6 pieces2_06 pieces2_06_0 pieces2_06_1 pieces2_06_2 pieces2_06_3 pieces2_06_4 pieces2_06_5
#print axioms proof2_06
end AK3.FactorBridge
