import AK3FactorBridgeNodeArithmetic
import AK3FactorBridgeOldFinal

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 800000

private theorem checked_perm_step (rev : ReverseAll) (env : LeafEnv) (gs : List Gate4)
    (v : Array Nat) (i : Nat) (g : Gate4) (atGate : gs[i]? = some g)
    (ok : gateTest gs v i = true) (lit : literalGateBound g) :
    nodeEval env (v[i]?.getD badId) =
      permGate env (fun j => nodeEval env (v[j]?.getD badId)) g := by
  let z := v[i]?.getD badId
  unfold gateTest at ok
  rw [atGate] at ok
  have hc : ((takeOldGate v g [z]).map Prod.fst == some z) = true :=
    (Bool.and_eq_true_iff.mp ok).2
  cases h : takeOldGate v g [z] with
  | none => simp [h] at hc
  | some p =>
    rcases p with ⟨z',rest⟩
    rw [h] at hc
    have eq : z' = z := Option.some.inj (beq_iff_eq.mp hc)
    change nodeEval env z = _
    rw [← eq]
    exact eval_old_gate rev env v g z' [z] rest lit h

private theorem permGate_prefix (env : LeafEnv) (a b : Nat → Perm5) (n : Nat) (g : Gate4)
    (pre : gatePrecedes n g) (h : ∀ j < n, a j = b j) :
    permGate env a g = permGate env b g := by
  rcases g with ⟨k,u,v,w⟩
  simp only [gatePrecedes,permGate] at pre ⊢
  by_cases h0 : k = 0
  · simp only [ite_eq_left h0] at pre ⊢
    rw [h u pre.1,h v pre.2]
  · by_cases h1 : k = 1
    · simp only [ite_eq_right h0,ite_eq_left h1] at pre ⊢
      rw [h u pre]
    · simp only [ite_eq_right h0,ite_eq_right h1]

def pushPerm (env : LeafEnv) (a : Array Perm5) (g : Gate4) : Array Perm5 :=
  a.push (permGate env (fun i => a[i]?.getD 1) g)

private theorem replay_fold (env : LeafEnv) (gs : List Gate4) (v : Nat → Perm5)
    (a : Array Perm5) (n : Nat)
    (ha : a.size = n) (same : ∀ i < n, a[i]?.getD 1 = v i)
    (steps : ∀ i g, gs[i]? = some g → gatePrecedes (n+i) g ∧ v (n+i) = permGate env v g) :
    ∀ i < n+gs.length,
      (gs.foldl (pushPerm env) a)[i]?.getD 1 = v i := by
  induction gs generalizing a n with
  | nil => simpa only [List.length_nil,Nat.add_zero,List.foldl_nil] using same
  | cons g gs ih =>
    have hs : gatePrecedes n g ∧ v n = permGate env v g := by
      simpa only [Nat.add_zero] using steps 0 g rfl
    let z := permGate env (fun i => a[i]?.getD 1) g
    have e : z = v n := (permGate_prefix env _ _ n g hs.1 same).trans hs.2.symm
    have news : ∀ j < n+1, (a.push z)[j]?.getD 1 = v j := by
      intro j hj
      rw [Array.getElem?_push,ha]
      by_cases he : j = n
      · subst j
        simpa only [ite_true,Option.getD_some] using e
      · have hlt : j < n := by omega
        simpa only [he,ite_false,hlt,ite_true] using same j hlt
    have follow : ∀ i t, gs[i]? = some t →
        gatePrecedes (n+1+i) t ∧ v (n+1+i) = permGate env v t := by
      intro i t ht
      rw [show n+1+i = n+(i+1) by omega]
      exact steps (i+1) t ht
    have hh := ih (a.push z) (n+1) (by simp [ha]) news follow
    intro i hi
    exact hh i (by simp only [List.length_cons] at hi; omega)

def legacyPermTerms (env : LeafEnv) (gs : List Gate4) (rs : List (Nat × Nat)) :
    List (Perm5 × Perm5) :=
  let vals := gs.foldl (pushPerm env) #[]
  rs.map fun (l,r) => (vals[l]?.getD 1,vals[r]?.getD 1)

def evalPairs (env : LeafEnv) (xs : List (Nat × Nat)) : List (Perm5 × Perm5) :=
  xs.map fun (l,r) => (nodeEval env l,nodeEval env r)

def literalGatesOK (gs : List Gate4) : Bool :=
  gs.all fun g => decide (3 < g.1 → g.2.1 < 60)

theorem legacy_generic_perm (rev : ReverseAll) (env : LeafEnv) (gs : List Gate4)
    (rs : List (Nat × Nat)) (vs : Array Nat)
    (bound : rs.all (fun (i,j) => decide (i < gs.length ∧ j < gs.length)) = true)
    (lit : literalGatesOK gs = true)
    (checked : ∀ i < gs.length, gateTest gs vs i = true) :
    legacyPermTerms env gs rs =
      evalPairs env (rs.map (fun (a,b) => (vs[a]?.getD badId,vs[b]?.getD badId))) := by
  let v := fun i : Nat => nodeEval env (vs[i]?.getD badId)
  have ts : ∀ i g, gs[i]? = some g →
      gatePrecedes (0+i) g ∧ v (0+i) = permGate env v g := by
    intro i g hi
    have hh : i < gs.length := by
      by_contra H
      have he : gs[i]? = none := List.getElem?_eq_none (by omega)
      rw [he] at hi
      cases hi
    have gmem : g ∈ gs := List.mem_of_getElem? hi
    have ht : literalGateBound g := by
      unfold literalGateBound
      exact of_decide_eq_true (List.all_eq_true.mp lit g gmem)
    simpa only [Nat.zero_add] using
      And.intro (gateTest_sound rev gs vs i g hi (checked i hh)).1
        (checked_perm_step rev env gs vs i g hi (checked i hh) ht)
  have main := replay_fold env gs v (#[] : Array Perm5) 0 rfl (by intro _ h; omega) ts
  have roots (p : Nat × Nat) (h : p ∈ rs) : p.1 < gs.length ∧ p.2 < gs.length :=
    of_decide_eq_true (List.all_eq_true.mp bound p h)
  unfold legacyPermTerms evalPairs
  rw [List.map_map]
  dsimp only
  apply List.map_congr_left
  intro p h
  rcases p with ⟨a,b⟩
  have ha := roots (a,b) h
  simp only [Nat.zero_add] at main
  exact Prod.ext (main a ha.1) (main b ha.2)

theorem legacy_perm (env : LeafEnv) (k : Nat) (hk : k < 6)
    (bound : archiveBound k = true)
    (lit : literalGatesOK (oldCode k).1 = true)
    (checked : ∀ i < (oldCode k).1.length, testOld k i = true) :
    legacyPermTerms env (oldCode k).1 (oldCode k).2.1 =
      evalPairs env (newRoots k) := by
  rw [all_plan_coefficient_ids k hk]
  exact legacy_generic_perm every_reverse env (oldCode k).1 (oldCode k).2.1
    (oldCode k).2.2 bound lit checked

#print axioms legacy_perm
end
end AK3.FactorBridge
