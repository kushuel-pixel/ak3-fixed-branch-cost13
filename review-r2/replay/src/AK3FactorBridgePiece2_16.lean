import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_16 : RowPieces :=
  ⟨⟨1201,1202,[1179, 1196, 1197, 1198, 121, 122, 1199, 1200, 1201],[786, 787, 878, 879, 1202]⟩,⟨1210,1226,[1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210],[1222, 1223, 1224, 1225, 582, 583, 933, 934, 1226]⟩,58,[],[1229, 1227, 1228, 1230, 1231, 1232, 1233, 1234, 1235, 1236]⟩
theorem pieces2_16_0 : testA (routeAt 2 16).left pieces2_16.left = true := by decide +kernel
theorem pieces2_16_1 : testB (routeAt 2 16).left pieces2_16.left = true := by decide +kernel
theorem pieces2_16_2 : testA (routeAt 2 16).right pieces2_16.right = true := by decide +kernel
theorem pieces2_16_3 : testB (routeAt 2 16).right pieces2_16.right = true := by decide +kernel
theorem pieces2_16_4 : testPre (routeAt 2 16) pieces2_16 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 16 = (1232, 1236) := by
  have hr : AK3.FactorLower.Shortlist.roots2[16]? = some (703, 707) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 16) pieces2_16.left.last pieces2_16.right.last pieces2_16.prefixResult pieces2_16.coreReceipt ==
    some ((1232, 1236),[])) = true := by decide +kernel

theorem pieces2_16_5 : testCoreAt 2 16 pieces2_16 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_16 (rev : ReverseAll) : idRow lowIds (routeAt 2 16) = archivedAt 2 16 :=
  all_pieces_sound rev 2 16 pieces2_16 pieces2_16_0 pieces2_16_1 pieces2_16_2 pieces2_16_3 pieces2_16_4 pieces2_16_5
#print axioms proof2_16
end AK3.FactorBridge
