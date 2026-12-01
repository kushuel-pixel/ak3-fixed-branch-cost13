import AK3FactorBridgeFirstPackedLinks
import AK3FactorBridgePackedLinkData
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower.Shortlist
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

def packedLinksAt : Nat → List (Nat × Nat × Nat)
  | 0 => links0 | 1 => links1 | 2 => links2 | 3 => links3 | 4 => links4 | _ => []

def packedAct (k : Nat) : Nat := packedLinkReps[k]?.getD 0

def auditLinkDigit (k : Nat) (a : Code) : Bool :=
  let g := rawAct (aidx k)
  let d := slot (packedAct k) a.val
  decide (d < 60) &&
    (List.finRange 5).all fun t => p (code d) t == g.1 (p a (g.2 t))

def auditOneAct (k : Nat) : Bool := (List.finRange 60).all (auditLinkDigit k)

private def actualCycleTuple (k i : Nat) : Nat :=
  (route ((cycleRows[k]?.getD [])[i]?.getD badId)).here

def packedRecordsAt (k : Nat) : List (Nat × Nat × Nat) := packedLinkRecords[k]?.getD []

def checkPackedRecords (k : Nat) : Bool :=
  let rs := packedRecordsAt k
  let old := rs.map fun (i,j,g) => (i,j,packedAct g)
  let src := rs.map fun (i,j,g) => (actualCycleTuple k i,actualCycleTuple k j,g)
  (old == packedLinksAt k) && (src == sourceLinks[k]?.getD []) &&
    rs.all (fun (i,j,_) => decide (i < (cycleRows[k]?.getD []).length ∧ j < (cycleRows[k]?.getD []).length))

theorem all_packed_records (k : Nat) (hk : k < 5) : checkPackedRecords k = true := by
  interval_cases k <;> decide +kernel

theorem packed_act_value (k : Nat) (ok : auditOneAct k = true) (a b : Code)
    (h : decode b = act k * decode a * (act k)⁻¹) :
    slot (packedAct k) a.val = b.val := by
  have hc := List.all_eq_true.mp ok a (List.mem_finRange a)
  simp only [auditLinkDigit,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ht : decode (code (slot (packedAct k) a.val)) = act k * decode a * (act k)⁻¹ := by
    apply Equiv.ext
    intro t
    change p (code (slot (packedAct k) a.val)) t =
      (rawAct (aidx k)).1 (p a ((rawAct (aidx k)).2 t))
    exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 t (List.mem_finRange t))
  have hh := congrArg Fin.val (decode_inj (ht.trans h.symm))
  have he : (code (slot (packedAct k) a.val)).val = slot (packedAct k) a.val :=
    Nat.mod_eq_of_lt hc.1
  exact he.symm.trans hh

#print axioms all_packed_records
#print axioms packed_act_value
end
end AK3.FactorBridge
