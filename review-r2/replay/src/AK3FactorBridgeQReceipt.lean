import AK3FactorBridgePackedReplay

namespace AK3.FactorBridge
open AK3.FactorWitness
noncomputable section
set_option maxHeartbeats 750000

private theorem acceptedLookup {k a b c z : Nat} {s rest : List Nat}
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

private theorem valCode (c : Code) : code c.val = c :=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

theorem eval_takeQ (rev : ReverseAll) (env : LeafEnv) (i z : Nat) (s rest : List Nat)
    (hs : takeQ i s = some (z,rest)) :
    nodeEval env z = ev env (qExpr i) := by
  let a := tuple i 0
  let b := tuple i 1
  let c := tuple i 5
  let t := readW codeOps (tuple i) tWord
  change (if t.val=0 then pure 0 else if b.val≠0 then takeLookup 3 b.val t.val 0
    else if a.val=0 ∧ c.val=0 then pure t.val else takeLookup 2 a.val c.val t.val) s = some (z,rest) at hs
  change nodeEval env z = ev env (if t.val=0 then ez else if b.val≠0 then .exponent b t
    else if a.val=0 ∧ c.val=0 then .lit t else .skeleton a c t)
  by_cases ht : t.val = 0
  · rw [ite_eq_left ht] at hs ⊢
    rw [follow_pure 0 z s rest hs,eval_lit env (by decide : 0 < 60),ev_zero]
    exact decode_one
  rw [ite_eq_right ht] at hs ⊢
  by_cases hb : b.val ≠ 0
  · rw [ite_eq_left hb] at hs ⊢
    have he := follow_lookup rev 3 b.val t.val 0 z s rest hs
    have ⟨ha,hb',_,hz⟩ := acceptedLookup hs
    rw [he] at hz ⊢
    rw [eval_lookup_exponent env ha hb' hz,valCode,valCode]
    rfl
  rw [ite_eq_right hb] at hs ⊢
  by_cases hac : a.val = 0 ∧ c.val = 0
  · rw [ite_eq_left hac] at hs ⊢
    rw [follow_pure t.val z s rest hs,eval_lit env t.isLt,valCode]
    rfl
  rw [ite_eq_right hac] at hs ⊢
  have he := follow_lookup rev 2 a.val c.val t.val z s rest hs
  have ⟨ha,hc,hd,hz⟩ := acceptedLookup hs
  rw [he] at hz ⊢
  rw [eval_lookup_skeleton env ha hc hd hz,valCode,valCode,valCode]
  rfl

#print axioms eval_takeQ
end
end AK3.FactorBridge
