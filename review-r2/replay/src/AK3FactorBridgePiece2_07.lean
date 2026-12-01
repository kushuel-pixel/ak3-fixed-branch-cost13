import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_07 : RowPieces :=
  ⟨⟨877,880,[850, 851, 852, 853, 854, 855, 856, 874, 875, 876, 877],[786, 787, 878, 879, 880]⟩,⟨892,919,[850, 851, 852, 853, 854, 855, 856, 892],[910, 911, 912, 913, 786, 787, 914, 915, 916, 582, 583, 917, 918, 919]⟩,856,[850, 851, 852, 853, 854, 855, 856],[920, 921, 922, 891, 923, 924, 925, 823, 926]⟩
theorem pieces2_07_0 : testA (routeAt 2 7).left pieces2_07.left = true := by decide +kernel
theorem pieces2_07_1 : testB (routeAt 2 7).left pieces2_07.left = true := by decide +kernel
theorem pieces2_07_2 : testA (routeAt 2 7).right pieces2_07.right = true := by decide +kernel
theorem pieces2_07_3 : testB (routeAt 2 7).right pieces2_07.right = true := by decide +kernel
theorem pieces2_07_4 : testPre (routeAt 2 7) pieces2_07 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 7 = (923, 926) := by
  have hr : AK3.FactorLower.Shortlist.roots2[7]? = some (388, 391) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 7) pieces2_07.left.last pieces2_07.right.last pieces2_07.prefixResult pieces2_07.coreReceipt ==
    some ((923, 926),[])) = true := by decide +kernel

theorem pieces2_07_5 : testCoreAt 2 7 pieces2_07 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_07 (rev : ReverseAll) : idRow lowIds (routeAt 2 7) = archivedAt 2 7 :=
  all_pieces_sound rev 2 7 pieces2_07 pieces2_07_0 pieces2_07_1 pieces2_07_2 pieces2_07_3 pieces2_07_4 pieces2_07_5
#print axioms proof2_07
end AK3.FactorBridge
