import AK3FactorBridgeQReceipt

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 1200000

def Sem (E : LeafEnv) (p : Trial Nat) (g : Perm5) : Prop :=
  ∀ z s rest, p s = some (z,rest) → nodeEval E z = g

theorem sem_pure (E : LeafEnv) (z : Nat) : Sem E (pure z) (nodeEval E z) := by
  intro a s rest h
  rw [follow_pure z a s rest h]

theorem sem_bind (E : LeafEnv) {B' : Type} {m : Trial Nat} {n : Nat → Trial B'}
    {g : Perm5} {P : B' → Prop}
    (hm : Sem E m g) (hn : ∀ a, nodeEval E a = g →
      ∀ z s rest, n a s = some (z,rest) → P z) :
    ∀ z s rest, tbind m n s = some (z,rest) → P z := by
  intro z s rest h
  unfold tbind at h
  cases hv : m s with
  | none => rw [hv] at h; cases h
  | some q =>
    rcases q with ⟨a,r⟩
    rw [hv] at h
    exact hn a (hm a s r hv) z r rest h

theorem sem_bind_nat (E : LeafEnv) {m : Trial Nat} {n : Nat → Trial Nat} {g q : Perm5}
    (hm : Sem E m g) (hn : ∀ a, nodeEval E a = g → Sem E (n a) q) :
    Sem E (m >>= n) q :=
  sem_bind E hm hn

theorem sem_mul (rev : ReverseAll) (E : LeafEnv) (a b : Nat) :
    Sem E (takeMul a b) (nodeEval E a * nodeEval E b) :=
  eval_takeMul rev E a b

theorem sem_inv (rev : ReverseAll) (E : LeafEnv) (a : Nat) :
    Sem E (takeInv a) (nodeEval E a)⁻¹ :=
  eval_takeInv rev E a

theorem sem_q (rev : ReverseAll) (E : LeafEnv) (h : B) (ok : LeafOK E h) (i : Nat) :
    Sem E (takeQ i) (knownAt h i) := by
  intro z s rest hs
  exact (eval_takeQ rev E i z s rest hs).trans (ok i)

theorem sem_conj (rev : ReverseAll) (E : LeafEnv) (a b : Nat) :
    Sem E (takeConj a b) (nodeEval E a * nodeEval E b * (nodeEval E a)⁻¹) := by
  unfold takeConj
  apply sem_bind_nat E (sem_mul rev E a b)
  intro m hm
  apply sem_bind_nat E (sem_inv rev E a)
  intro z hz
  rw [← hm,← hz]
  exact sem_mul rev E _ _

def regPerm (E : LeafEnv) (v : Array Nat) (j : Nat) := nodeEval E (v[j]?.getD badId)

private theorem sem_atom (rev : ReverseAll) (E : LeafEnv) (h : B) (ok : LeafOK E h)
    (v : Array Nat) (k j : Nat) :
    Sem E (takeAtom v k j) (atom h (regPerm E v) 1 1 k j) := by
  unfold takeAtom atom
  by_cases h0 : k = 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    exact sem_q rev E h ok j
  rw [ite_eq_right h0,ite_eq_right h0]
  by_cases h1 : k = 1
  · rw [ite_eq_left h1,ite_eq_left h1]
    exact sem_pure E _
  rw [ite_eq_right h1,ite_eq_right h1,ite_self]
  have hz : nodeEval E 0 = 1 := (eval_lit E (by decide : 0 < 60)).trans decode_one
  rw [← hz]
  exact sem_pure E 0

def termLiterals (xs : List Term) : Prop :=
  ∀ q ∈ xs, q.1 < 60

theorem sem_product (rev : ReverseAll) (E : LeafEnv) (h : B) (ok : LeafOK E h)
    (v : Array Nat) (xs : List Term) (seed : Nat) (lit : termLiterals xs) :
    Sem E (takeProduct v xs seed) (nodeEval E seed * knownProd h (regPerm E v) xs) := by
  induction xs generalizing seed with
  | nil =>
    change Sem E (pure seed) (nodeEval E seed * 1)
    rw [mul_one]
    exact sem_pure E seed
  | cons q qs ih =>
    rcases q with ⟨g,k,j⟩
    have hg : g < 60 := lit (g,k,j) (List.mem_cons_self ..)
    have htail : termLiterals qs := fun q hq => lit q (List.mem_cons_of_mem _ hq)
    unfold takeProduct
    apply sem_bind_nat E (sem_atom rev E h ok v k j)
    intro a ha
    apply sem_bind_nat E (sem_inv rev E a)
    intro b hb
    apply sem_bind_nat E (sem_conj rev E g b)
    intro c hc
    apply sem_bind_nat E (sem_mul rev E seed c)
    intro d hd
    have e : nodeEval E d * knownProd h (regPerm E v) qs =
        nodeEval E seed * knownProd h (regPerm E v) ((g,k,j)::qs) := by
      rw [hd,hc,hb,ha,eval_lit E hg]
      exact mul_assoc _ _ _
    rw [← e]
    exact ih d htail

#print axioms sem_product
end
end AK3.FactorBridge
