import AK3FactorBridgePackedAct00
import AK3FactorBridgePackedAct02
import AK3FactorBridgePackedAct03
import AK3FactorBridgePackedAct05
import AK3FactorBridgePackedAct06
import AK3FactorBridgePackedAct07
import AK3FactorBridgePackedAct08
import AK3FactorBridgePackedAct09
import AK3FactorBridgePackedAct10
import AK3FactorBridgePackedAct11
import AK3FactorBridgePackedAct12
import AK3FactorBridgePackedLinkAudit
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
def usedPackedActs : List Nat := [0,2,3,5,6,7,8,9,10,11,12]

theorem audited_action (a : Nat) (h : a ∈ usedPackedActs) : auditOneAct a = true := by
  simp only [usedPackedActs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_act_0
  · exact packed_act_2
  · exact packed_act_3
  · exact packed_act_5
  · exact packed_act_6
  · exact packed_act_7
  · exact packed_act_8
  · exact packed_act_9
  · exact packed_act_10
  · exact packed_act_11
  · exact packed_act_12

private theorem record_actions (k : Nat) (hk : k < 5) :
    (packedRecordsAt k).all (fun r => decide (r.2.2 ∈ usedPackedActs)) = true := by
  interval_cases k <;> decide +kernel

theorem packed_record_action (k : Nat) (hk : k < 5) (r : Nat × Nat × Nat)
    (hr : r ∈ packedRecordsAt k) : auditOneAct r.2.2 = true :=
  audited_action _ (of_decide_eq_true (List.all_eq_true.mp (record_actions k hk) _ hr))

#print axioms packed_record_action
end AK3.FactorBridge
