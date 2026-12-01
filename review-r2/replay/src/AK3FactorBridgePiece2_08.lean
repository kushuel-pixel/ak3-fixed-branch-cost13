import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces2_08 : RowPieces :=
  ⟨⟨932,935,[910, 927, 928, 929, 786, 787, 930, 931, 932],[582, 583, 933, 934, 935]⟩,⟨938,948,[936, 937, 938],[944, 945, 946, 947, 584, 585, 600, 601, 948]⟩,39,[],[951, 949, 950, 952, 953, 954, 955, 956, 957, 958]⟩
theorem pieces2_08_0 : testA (routeAt 2 8).left pieces2_08.left = true := by decide +kernel
theorem pieces2_08_1 : testB (routeAt 2 8).left pieces2_08.left = true := by decide +kernel
theorem pieces2_08_2 : testA (routeAt 2 8).right pieces2_08.right = true := by decide +kernel
theorem pieces2_08_3 : testB (routeAt 2 8).right pieces2_08.right = true := by decide +kernel
theorem pieces2_08_4 : testPre (routeAt 2 8) pieces2_08 = true := by decide +kernel
private theorem archived_pair : archivedAt 2 8 = (954, 958) := by
  have hr : AK3.FactorLower.Shortlist.roots2[8]? = some (420, 424) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert2,Array.getElem?_append,Array.size_append,sz_oldIds2_0,sz_oldIds2_1,sz_oldIds2_2,sz_oldIds2_3,sz_oldIds2_4,sz_oldIds2_5,sz_oldIds2_6,sz_oldIds2_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 2 8) pieces2_08.left.last pieces2_08.right.last pieces2_08.prefixResult pieces2_08.coreReceipt ==
    some ((954, 958),[])) = true := by decide +kernel

theorem pieces2_08_5 : testCoreAt 2 8 pieces2_08 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof2_08 (rev : ReverseAll) : idRow lowIds (routeAt 2 8) = archivedAt 2 8 :=
  all_pieces_sound rev 2 8 pieces2_08 pieces2_08_0 pieces2_08_1 pieces2_08_2 pieces2_08_3 pieces2_08_4 pieces2_08_5
#print axioms proof2_08
end AK3.FactorBridge
