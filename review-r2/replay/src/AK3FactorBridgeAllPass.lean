import AK3FactorBridgePackedLinkMeaning
import AK3FactorBridgeSixthReturn
import AK3FactorBridgeFirstPass
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.FactorLower.Shortlist AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 450000

private theorem step (l r x y : Code)
    (e : decode x = decode l * decode y * decode r) : nextValue l x r = y := by
  apply decode_inj
  simp only [nextValue,packed_ops_eq,decode_mul,decode_inv,e]
  group

private theorem cycle_codes (ps : List (Code × Code)) (a : Nat) (rest : List Nat) (z : Nat)
    (C : Nat → Code) (coeff : Nat → Perm5 × Perm5)
    (hps : decodedPairs ps = (a::rest).map coeff)
    (eqs : ∀ x y, (x,y) ∈ (a::rest).zip (rest++[z]) →
      decode (C x) = (coeff x).1 * decode (C y) * (coeff x).2) :
    walkValue ps (C a) = C z ∧ phases ps (C a) = (a::rest).map C := by
  induction rest generalizing a ps with
  | nil =>
    cases ps with
    | nil => cases hps
    | cons p ps =>
      rcases p with ⟨l,r⟩
      change (decode l,decode r) :: decodedPairs ps = [coeff a] at hps
      have hd := List.cons.inj hps
      have hs : ps = [] := by cases ps <;> [rfl; cases hd.2]
      subst ps
      have e := eqs a z (by simp)
      rw [← hd.1] at e
      simp only [walkValue,phases,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,
        step l r (C a) (C z) e,and_self]
  | cons b rest ih =>
    cases ps with
    | nil => cases hps
    | cons p ps =>
      rcases p with ⟨l,r⟩
      change (decode l,decode r) :: decodedPairs ps = coeff a :: (b::rest).map coeff at hps
      have hd := List.cons.inj hps
      have e := eqs a b (by simp)
      rw [← hd.1] at e
      have hh := ih ps b hd.2 (fun x y hm =>
        eqs x y (by simp only [List.cons_append,List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm))
      have st := step l r (C a) (C b) e
      refine ⟨?_,?_⟩
      · change walkValue ps (nextValue l (C a) r) = C z
        rw [st]
        exact hh.1
      · simp only [phases,st,hh.2,List.map_cons]

private theorem slot_trace_phase (ps : List (Code × Code)) (x : Code) (k : Nat)
    (C : Nat → Code) (ph : phases ps x = (cyclesAt k).map C)
    (p : Nat) (hp : p < (cyclesAt k).length) :
    slot (trace ps x 0 0).2 p = (C (phaseIndex k p)).val := by
  have e : (phases ps x)[p]? = some (C (phaseIndex k p)) := by
    rw [ph,List.getElem?_map]
    unfold phaseIndex
    rw [List.getElem?_eq_getElem hp]
    rfl
  simpa only [Nat.zero_add] using (trace_result ps x 0 0 (by decide)).2 p _ e

private theorem generic_packed_check (ps : List (Code × Code)) (x : Code) (d : B) (k : Nat)
    (hk : k < 5) (C : Nat → Code) (chooseCode : ∀ i, decode (C i) = actualLow d i)
    (closed : walkValue ps x = x) (ph : phases ps x = (cyclesAt k).map C) :
    testPairs ps (packedLinksAt k) = true := by
  have terminal : (trace ps x 0 0).1 = x :=
    (trace_result ps x 0 0 (by decide)).1.trans closed
  have allLinks : (packedLinksAt k).all (fun (p,q,g) =>
      slot (trace ps x 0 0).2 q == slot g (slot (trace ps x 0 0).2 p)) = true := by
    rw [packed_list_records k hk,List.all_map]
    apply List.all_eq_true.mpr
    intro entry hr
    rcases entry with ⟨p,q,g⟩
    change (slot (trace ps x 0 0).2 q == slot (packedAct g) (slot (trace ps x 0 0).2 p)) = true
    have ⟨hp,hq⟩ := packed_record_lengths k hk p q g hr
    rw [slot_trace_phase ps x k C ph p hp,slot_trace_phase ps x k C ph q hq]
    have ha : decode (C (phaseIndex k q)) = act g * decode (C (phaseIndex k p)) * (act g)⁻¹ := by
      rw [chooseCode,chooseCode]
      exact phase_link_actual k hk p q g hr d
    have ha' : slot (packedAct g) (C (phaseIndex k p)).val =
        (C (phaseIndex k q)).val :=
      packed_act_value g (packed_record_action k hk (p,q,g) hr)
        (C (phaseIndex k p)) (C (phaseIndex k q)) ha
    exact show ((C (phaseIndex k q)).val == slot (packedAct g) (C (phaseIndex k p)).val) = true from
      beq_iff_eq.mpr ha'.symm
  have traceok : checkStart ps (packedLinksAt k) x = true := by
    change (((trace ps x 0 0).1 == x) && (packedLinksAt k).all (fun (p,q,g) =>
      slot (trace ps x 0 0).2 q == slot g (slot (trace ps x 0 0).2 p))) = true
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr terminal,allLinks⟩
  have valcode (y : Code) : code y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
  have inRange (y : Code) : y.val ∈ List.range 60 := List.mem_range.mpr y.isLt
  unfold testPairs
  simp only [Bool.and_eq_true]
  constructor
  · apply List.any_eq_true.mpr
    refine ⟨(packedOps.inv x).val,inRange _,?_⟩
    rw [valcode,walk_closed_product ps x closed]
    exact beq_self_eq_true _
  · exact List.any_eq_true.mpr ⟨x.val,inRange _,by simpa only [valcode] using traceok⟩

def exponentFor (k n : Nat) : Nat := if k=0 then n%2 else if k=1 then n%6 else n
def codePairsFor (w : List Signed) (k : Nat) : List (Code × Code) :=
  readPairs (reducedInput w) (exponentFor k (packedPower w)) (oldCode k).1 (oldCode k).2.1

private theorem decoded_actual (w : List Signed) (k : Nat) (hk : k < 5) :
    decodedPairs (codePairsFor w k) = exactPairsFor w k := by
  interval_cases k
  · exact (first_pairs_mod_two _ _).symm
  · exact (second_pairs_mod_six _ _).symm
  · rfl
  · rfl
  · rfl

private theorem nonempty_cycles (k : Nat) (hk : k < 5) : cyclesAt k ≠ [] := by
  interval_cases k <;> decide +kernel

theorem original_passes_plan (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) (k : Nat) (hk : k < 5) :
    testPairs (codePairsFor w k) (packedLinksAt k) = true := by
  classical
  let C := fun i : Nat => Classical.choose (low_in_codes d i)
  have chooseCode (i : Nat) : decode (C i) = actualLow d i :=
    Classical.choose_spec (low_in_codes d i)
  cases he : cyclesAt k with
  | nil => exact (nonempty_cycles k hk he).elim
  | cons a rest =>
    have eq := (decoded_actual w k hk).trans (all_cycle_coefficients w k (by omega))
    rw [he] at eq
    have h := cycle_codes (codePairsFor w k) a rest a C
      (coeffPair (liftedInput w) (inputRegs w)) eq (by
        intro x y hi
        simp only [chooseCode]
        apply all_cycle_solution_equations j d w sol k (by omega) x y
        rw [he]
        exact hi)
    apply generic_packed_check (codePairsFor w k) (C a) d k hk C chooseCode h.1
    rw [he]
    exact h.2

#print axioms original_passes_plan
end
end AK3.FactorBridge
