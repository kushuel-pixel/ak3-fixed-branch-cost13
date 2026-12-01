import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_10 : RowPieces :=
  ⟨⟨998,999,[976, 993, 994, 995, 584, 585, 996, 997, 998],[610, 611, 633, 634, 999]⟩,⟨1007,1023,[1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007],[1019, 1020, 1021, 1022, 648, 649, 692, 693, 1023]⟩,57,[],[1026, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033]⟩
theorem pieces2_10_0 : testA (routeAt 2 10).left pieces2_10.left = true := by decide +kernel
theorem pieces2_10_1 : testB (routeAt 2 10).left pieces2_10.left = true := by decide +kernel
theorem pieces2_10_2 : testA (routeAt 2 10).right pieces2_10.right = true := by decide +kernel
theorem pieces2_10_3 : testB (routeAt 2 10).right pieces2_10.right = true := by decide +kernel
theorem pieces2_10_4 : testPre (routeAt 2 10) pieces2_10 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 10 = (1029, 1033) := by
  have hr : AK3.FactorLower.Shortlist.roots2[10]? = some (497, 501) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 10) pieces2_10.left.last pieces2_10.right.last pieces2_10.prefixResult pieces2_10.coreReceipt ==
    some ((1029, 1033),[])) = true := by decide +kernel

theorem pieces2_10_5 : testCoreAt 2 10 pieces2_10 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_10 (rev : ReverseAll) : idRow lowIds (routeAt 2 10) = archivedAt 2 10 :=
  all_pieces_sound rev 2 10 pieces2_10 pieces2_10_0 pieces2_10_1 pieces2_10_2 pieces2_10_3 pieces2_10_4 pieces2_10_5
#print axioms proof2_10
end AK3.FactorBridge
