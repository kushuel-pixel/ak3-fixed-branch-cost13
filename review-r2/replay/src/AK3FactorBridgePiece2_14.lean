import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_14 : RowPieces :=
  ⟨⟨1137,1138,[1115, 1132, 1133, 1134, 659, 660, 1135, 1136, 1137],[779, 780, 802, 803, 1138]⟩,⟨1141,1151,[1139, 1140, 1141],[1147, 1148, 1149, 1150, 121, 122, 847, 848, 1151]⟩,19,[],[1154, 1152, 1153, 1155, 1156, 1157, 1158, 1159, 1160, 1161]⟩
theorem pieces2_14_0 : testA (routeAt 2 14).left pieces2_14.left = true := by decide +kernel
theorem pieces2_14_1 : testB (routeAt 2 14).left pieces2_14.left = true := by decide +kernel
theorem pieces2_14_2 : testA (routeAt 2 14).right pieces2_14.right = true := by decide +kernel
theorem pieces2_14_3 : testB (routeAt 2 14).right pieces2_14.right = true := by decide +kernel
theorem pieces2_14_4 : testPre (routeAt 2 14) pieces2_14 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 14 = (1157, 1161) := by
  have hr : AK3.FactorLower.Shortlist.roots2[14]? = some (626, 630) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 14) pieces2_14.left.last pieces2_14.right.last pieces2_14.prefixResult pieces2_14.coreReceipt ==
    some ((1157, 1161),[])) = true := by decide +kernel

theorem pieces2_14_5 : testCoreAt 2 14 pieces2_14 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_14 (rev : ReverseAll) : idRow lowIds (routeAt 2 14) = archivedAt 2 14 :=
  all_pieces_sound rev 2 14 pieces2_14 pieces2_14_0 pieces2_14_1 pieces2_14_2 pieces2_14_3 pieces2_14_4 pieces2_14_5
#print axioms proof2_14
end AK3.FactorBridge
