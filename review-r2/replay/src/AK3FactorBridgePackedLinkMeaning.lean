import AK3FactorBridgePackedLinkDone
import AK3FactorBridgeAllCycleValues
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower.Shortlist AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 2000000

def phaseIndex (k p : Nat) : Nat := (cyclesAt k)[p]?.getD badId

theorem packed_record_lengths (k : Nat) (hk : k < 5) (p q g : Nat)
    (mem : (p,q,g) ∈ packedRecordsAt k) :
    p < (cyclesAt k).length ∧ q < (cyclesAt k).length := by
  have hp := all_packed_records k hk
  simp only [checkPackedRecords,Bool.and_eq_true,beq_iff_eq] at hp
  exact of_decide_eq_true (List.all_eq_true.mp hp.2 _ mem)

theorem packed_list_records (k : Nat) (hk : k < 5) :
    packedLinksAt k = (packedRecordsAt k).map (fun (p,q,g) => (p,q,packedAct g)) := by
  have hp := all_packed_records k hk
  simp only [checkPackedRecords,Bool.and_eq_true,beq_iff_eq] at hp
  exact hp.1.1.symm

/-- The checked phase numbers and table index of each old link refer to the
    same two evaluations of a single free-group word. -/
theorem phase_link_actual (k : Nat) (hk : k < 5) (p q g : Nat)
    (mem : (p,q,g) ∈ packedRecordsAt k) (d : B) :
    actualLow d (phaseIndex k q) =
      act g * actualLow d (phaseIndex k p) * (act g)⁻¹ := by
  have hc := all_packed_records k hk
  simp only [checkPackedRecords,Bool.and_eq_true,beq_iff_eq] at hc
  have h : ((route (phaseIndex k p)).here,(route (phaseIndex k q)).here,g)
      ∈ (sourceLinks[k]?.getD []) := by
    rw [← hc.1.2]
    exact List.mem_map.mpr ⟨(p,q,g),mem,rfl⟩
  have hl : sourceLinks.length = 6 := rfl
  have hb : k < sourceLinks.length := by omega
  rw [List.getElem?_eq_getElem hb,Option.getD_some] at h
  exact all_same_word_links _ _ _
    (List.mem_flatten.mpr ⟨sourceLinks[k],List.getElem_mem hb,h⟩) _

#print axioms phase_link_actual
#print axioms packed_list_records
end
end AK3.FactorBridge
