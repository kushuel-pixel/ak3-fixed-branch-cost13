import AK3FactorBridgeSemProduct
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 1100000

def SemPair (E : LeafEnv) (p : Trial (Nat × Nat)) (g : Perm5 × Perm5) : Prop :=
  ∀ z s rest, p s = some (z,rest) → (nodeEval E z.1,nodeEval E z.2) = g

theorem sem_bind_pair (E : LeafEnv) {m : Trial Nat} {n : Nat → Trial (Nat × Nat)}
    {g : Perm5} {q : Perm5 × Perm5}
    (hm : Sem E m g) (hn : ∀ a, nodeEval E a = g → SemPair E (n a) q) :
    SemPair E (do let a ← m; n a) q :=
  sem_bind E hm hn

theorem sem_pair_pure (E : LeafEnv) (a b : Nat) :
    SemPair E (pure (a,b)) (nodeEval E a,nodeEval E b) := by
  intro z s rest h
  rw [follow_pure (a,b) z s rest h]

def semanticBase (h : B) (v : Nat → Perm5) (r : Route) : Perm5 :=
  let R := decode (code r.edge)
  R * knownProd h v r.right * R⁻¹ * (knownProd h v r.left)⁻¹

def semanticLeft (h : B) (v : Nat → Perm5) (r : Route) (nb : Perm5) : Perm5 :=
  if r.cross=8 then 1
  else nb * (decode (code r.edge) * knownProd h v (pre r) * decode (code (mid r).1))

def semanticRow (h : B) (v : Nat → Perm5) (r : Route) : Perm5 × Perm5 :=
  let b := (semanticBase h v r)⁻¹
  let c := semanticLeft h v r b
  (c,c⁻¹ * b * knownAt h r.here)

private theorem eval_z (E : LeafEnv) : nodeEval E 0 = 1 :=
  (eval_lit E (by decide : 0 < 60)).trans decode_one

theorem sem_product_zero (rev : ReverseAll) (E : LeafEnv) (h : B) (ok : LeafOK E h)
    (v : Array Nat) (xs : List Term) (lit : termLiterals xs) :
    Sem E (takeProduct v xs 0) (knownProd h (regPerm E v) xs) := by
  simpa only [eval_z,one_mul] using sem_product rev E h ok v xs 0 lit

theorem sem_left (rev : ReverseAll) (E : LeafEnv) (h : B) (ok : LeafOK E h)
    (v : Array Nat) (r : Route) (b : Nat) (edge : r.edge < 60)
    (preLit : termLiterals (pre r)) (midLit : (mid r).1 < 60) :
    Sem E (takeLeft v r b) (semanticLeft h (regPerm E v) r (nodeEval E b)) := by
  unfold takeLeft semanticLeft
  split_ifs
  · rw [← eval_z E]
    exact sem_pure E 0
  apply sem_bind_nat E (sem_product_zero rev E h ok v (pre r) preLit)
  intro p hp
  apply sem_bind_nat E (sem_mul rev E r.edge p)
  intro a ha
  apply sem_bind_nat E (sem_mul rev E a (mid r).1)
  intro z hz
  rw [← eval_lit E edge,← eval_lit E midLit,← hp,← ha,← hz]
  exact sem_mul rev E b z

/-- Any accepted row receipt computes the permutation pair, not just IDs. -/
theorem sem_row (rev : ReverseAll) (E : LeafEnv) (h : B) (ok : LeafOK E h)
    (v : Array Nat) (r : Route) (edge : r.edge < 60)
    (lLit : termLiterals r.left) (rLit : termLiterals r.right)
    (preLit : termLiterals (pre r)) (midLit : (mid r).1 < 60) :
    SemPair E (takeRow v r) (semanticRow h (regPerm E v) r) := by
  unfold takeRow
  apply sem_bind_pair E (sem_product_zero rev E h ok v r.left lLit)
  intro a ha
  apply sem_bind_pair E (sem_product_zero rev E h ok v r.right rLit)
  intro b hb
  apply sem_bind_pair E (sem_inv rev E r.edge)
  intro nr hnr
  apply sem_bind_pair E (sem_inv rev E a)
  intro na hna
  apply sem_bind_pair E (sem_mul rev E r.edge b)
  intro p hp
  apply sem_bind_pair E (sem_mul rev E p nr)
  intro q hq
  apply sem_bind_pair E (sem_mul rev E q na)
  intro B hB
  apply sem_bind_pair E (sem_inv rev E B)
  intro nb hnb
  apply sem_bind_pair E (sem_left rev E h ok v r nb edge preLit midLit)
  intro c hc
  apply sem_bind_pair E (sem_inv rev E c)
  intro nc hnc
  apply sem_bind_pair E (sem_mul rev E nc nb)
  intro cr hcr
  apply sem_bind_pair E (sem_q rev E h ok r.here)
  intro Q hQ
  apply sem_bind_pair E (sem_mul rev E cr Q)
  intro out hout
  have eb : nodeEval E nb = (semanticBase h (regPerm E v) r)⁻¹ := by
    rw [hnb,hB,hq,hp,hnr,hna,ha,hb,eval_lit E edge]
    rfl
  have ec : nodeEval E c = semanticLeft h (regPerm E v) r (semanticBase h (regPerm E v) r)⁻¹ :=
    hc.trans (congrArg (semanticLeft h (regPerm E v) r) eb)
  have eo : (nodeEval E c, nodeEval E out) = semanticRow h (regPerm E v) r := by
    rw [hout,hcr,hnc,hQ,eb,ec]
    rfl
  rw [← eo]
  exact sem_pair_pure E c out

#print axioms sem_row
end
end AK3.FactorBridge
