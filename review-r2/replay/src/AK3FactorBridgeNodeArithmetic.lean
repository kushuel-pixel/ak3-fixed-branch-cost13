import AK3FactorBridgeRankDone
import AK3FactorBridgeArchiveReceipt

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section

private theorem good_lookup {k a b c z : Nat} {s rest : List Nat}
    (hs : takeLookup k a b c s = some (z,rest)) :
    a < 4096 ∧ b < 4096 ∧ c < 4096 ∧ z < nodeBound := by
  cases s with
  | nil => cases hs
  | cons i s =>
    simp only [takeLookup] at hs
    split at hs
    next ok =>
      have he : i = z := (Prod.mk.inj (Option.some.inj hs)).1
      exact ⟨ok.1,ok.2.1,ok.2.2.1,he ▸ ok.2.2.2.2.1⟩
    next => cases hs

private theorem literal_code (c : Code) : code c.val = c :=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

private theorem zero_node (env : LeafEnv) : nodeEval env 0 = 1 :=
  (eval_lit env (by decide)).trans decode_one

theorem eval_takeMul (rev : ReverseAll) (env : LeafEnv) (a b z : Nat) (s rest : List Nat)
    (hs : takeMul a b s = some (z,rest)) :
    nodeEval env z = nodeEval env a * nodeEval env b := by
  unfold takeMul withMul at hs
  split at hs
  · rename_i ha
    have he := follow_pure b z s rest hs
    rw [he,ha,zero_node,one_mul]
  · split at hs
    · rename_i hb
      have he := follow_pure a z s rest hs
      rw [he,hb,zero_node,mul_one]
    · split at hs
      · rename_i hc
        let c := codeOps.mul (code a) (code b)
        have he := follow_pure c.val z s rest hs
        rw [he,eval_lit env c.isLt,literal_code,eval_lit env hc.1,eval_lit env hc.2]
        exact decode_mul _ _
      · obtain ⟨ha,hb,hc,hz⟩ := good_lookup hs
        have he := follow_lookup rev 0 a b 0 z s rest hs
        rw [he] at hz ⊢
        obtain ⟨low,eq⟩ := lookup_sound 0 a b 0 hz
        have r := all_node_ranks _ low hz
        unfold rankOK at r
        rw [eq,nodeArgs_idKey 0 a b 0 ha hb hc] at r
        exact eval_lookup_mul env ha hb hz r

theorem eval_takeInv (rev : ReverseAll) (env : LeafEnv) (a z : Nat) (s rest : List Nat)
    (hs : takeInv a s = some (z,rest)) :
    nodeEval env z = (nodeEval env a)⁻¹ := by
  unfold takeInv withInv at hs
  split at hs
  · rename_i ha
    let c := codeOps.inv (code a)
    have he := follow_pure c.val z s rest hs
    rw [he,eval_lit env c.isLt,literal_code,eval_lit env ha]
    exact decode_inv _
  · obtain ⟨ha,hb,hc,hz⟩ := good_lookup hs
    have he := follow_lookup rev 1 a 0 0 z s rest hs
    rw [he] at hz ⊢
    obtain ⟨low,eq⟩ := lookup_sound 1 a 0 0 hz
    have r := all_node_ranks _ low hz
    unfold rankOK at r
    rw [eq,nodeArgs_idKey 1 a 0 0 ha hb hc] at r
    exact eval_lookup_inv env ha hz r

/-- The legacy instruction set, interpreted in the permutation group. -/
def permGate (env : LeafEnv) (v : Nat → Perm5) : Gate4 → Perm5
  | (k,a,b,c) =>
    if k=0 then v a * v b
    else if k=1 then (v a)⁻¹
    else if k=2 then env.a (code a) (code b) (code c)
    else if k=3 then env.b (code a) (code b)
    else decode (code a)

def literalGateBound (g : Gate4) : Prop := 3 < g.1 → g.2.1 < 60

/-- A successful checker step denotes the corresponding permutation operation. -/
theorem eval_old_gate (rev : ReverseAll) (env : LeafEnv) (v : Array Nat)
    (g : Gate4) (z : Nat) (s rest : List Nat) (lit : literalGateBound g)
    (hs : takeOldGate v g s = some (z,rest)) :
    nodeEval env z = permGate env (fun i => nodeEval env (v[i]?.getD badId)) g := by
  rcases g with ⟨k,a,b,c⟩
  unfold takeOldGate at hs
  unfold permGate
  by_cases h0 : k = 0
  · simp only [if_pos h0] at hs ⊢
    exact eval_takeMul rev env _ _ z s rest hs
  by_cases h1 : k = 1
  · simp only [if_neg h0, if_pos h1] at hs ⊢
    exact eval_takeInv rev env _ z s rest hs
  by_cases h2 : k = 2
  · simp only [if_neg h0,if_neg h1,if_pos h2] at hs ⊢
    obtain ⟨ha,hb,hc,hz⟩ := good_lookup hs
    have he := follow_lookup rev 2 a b c z s rest hs
    rw [he] at hz ⊢
    exact eval_lookup_skeleton env ha hb hc hz
  by_cases h3 : k = 3
  · simp only [if_neg h0,if_neg h1,if_neg h2,if_pos h3] at hs ⊢
    obtain ⟨ha,hb,_,hz⟩ := good_lookup hs
    have he := follow_lookup rev 3 a b 0 z s rest hs
    rw [he] at hz ⊢
    exact eval_lookup_exponent env ha hb hz
  simp only [if_neg h0,if_neg h1,if_neg h2,if_neg h3] at hs ⊢
  have he := follow_pure a z s rest hs
  rw [he]
  have hlt : 3 < k := by omega
  exact eval_lit env (lit hlt)

#print axioms eval_old_gate
#print axioms eval_takeMul
#print axioms eval_takeInv
end
end AK3.FactorBridge
