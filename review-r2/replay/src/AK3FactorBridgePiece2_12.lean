import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_12 : RowPieces :=
  ⟨⟨1065,1066,[1044, 1061, 1062, 648, 649, 1063, 1064, 1065],[698, 699, 711, 712, 1066]⟩,⟨1073,1089,[1067, 1068, 1069, 1070, 1071, 1072, 1073],[1085, 1086, 1087, 1088, 659, 660, 768, 769, 1089]⟩,0,[],[1092, 1090, 1091, 1093, 1094, 1095, 1096, 1097, 1098, 1099]⟩
theorem pieces2_12_0 : testA (routeAt 2 12).left pieces2_12.left = true := by decide +kernel
theorem pieces2_12_1 : testB (routeAt 2 12).left pieces2_12.left = true := by decide +kernel
theorem pieces2_12_2 : testA (routeAt 2 12).right pieces2_12.right = true := by decide +kernel
theorem pieces2_12_3 : testB (routeAt 2 12).right pieces2_12.right = true := by decide +kernel
theorem pieces2_12_4 : testPre (routeAt 2 12) pieces2_12 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 12 = (1095, 1099) := by
  have hr : AK3.FactorLower.Shortlist.roots2[12]? = some (563, 567) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 12) pieces2_12.left.last pieces2_12.right.last pieces2_12.prefixResult pieces2_12.coreReceipt ==
    some ((1095, 1099),[])) = true := by decide +kernel

theorem pieces2_12_5 : testCoreAt 2 12 pieces2_12 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_12 (rev : ReverseAll) : idRow lowIds (routeAt 2 12) = archivedAt 2 12 :=
  all_pieces_sound rev 2 12 pieces2_12 pieces2_12_0 pieces2_12_1 pieces2_12_2 pieces2_12_3 pieces2_12_4 pieces2_12_5
#print axioms proof2_12
end AK3.FactorBridge
