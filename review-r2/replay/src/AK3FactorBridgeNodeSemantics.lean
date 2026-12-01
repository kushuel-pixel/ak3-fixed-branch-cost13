import AK3FactorBridgeReceiptKey
import AK3FactorBridgeSymbolicSound

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 500000

structure NodeArgs where
  tag : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def nodeArgs (s : Nat) : NodeArgs :=
  ⟨s/4096^3, s%4096, (s/4096)%4096, (s/4096^2)%4096⟩

theorem nodeArgs_idKey (k a b c : Nat)
    (ha : a < 4096) (hb : b < 4096) (hc : c < 4096) :
    nodeArgs (idKey k a b c) = ⟨k,a,b,c⟩ := by
  unfold nodeArgs idKey
  congr 1 <;> omega

/-- Nodes can only read smaller numbers. The defaults are used only for
   malformed nodes; interpretation lemmas below require successful lookup. -/
def nodeEval (env : LeafEnv) (i : Nat) : Perm5 :=
  if i < 60 then decode (code i)
  else
    let x := nodeArgs (signature i)
    if x.tag = 0 then
      if h : x.a < i ∧ x.b < i then nodeEval env x.a * nodeEval env x.b else 1
    else if x.tag = 1 then
      if h : x.a < i then (nodeEval env x.a)⁻¹ else 1
    else if x.tag = 2 then env.a (code x.a) (code x.b) (code x.c)
    else if x.tag = 3 then env.b (code x.a) (code x.b)
    else 1
termination_by i
decreasing_by
  all_goals first | exact h.1 | exact h.2 | exact h

theorem eval_lit (env : LeafEnv) {i : Nat} (hi : i < 60) :
    nodeEval env i = decode (code i) := by
  rw [nodeEval]
  simp only [hi,ite_true]

private theorem lookup_args {k a b c : Nat}
    (ha : a < 4096) (hb : b < 4096) (hc : c < 4096)
    (ok : lookup k a b c < nodeBound) :
    60 ≤ lookup k a b c ∧ nodeArgs (signature (lookup k a b c)) = ⟨k,a,b,c⟩ := by
  rcases lookup_sound k a b c ok with ⟨hl,hs⟩
  exact ⟨hl, hs ▸ nodeArgs_idKey k a b c ha hb hc⟩

theorem eval_lookup_mul (env : LeafEnv) {a b : Nat}
    (ha : a < 4096) (hb : b < 4096)
    (ok : lookup 0 a b 0 < nodeBound)
    (rank : a < lookup 0 a b 0 ∧ b < lookup 0 a b 0) :
    nodeEval env (lookup 0 a b 0) = nodeEval env a * nodeEval env b := by
  obtain ⟨hl,hs⟩ := lookup_args ha hb (by decide : 0 < 4096) ok
  rw [nodeEval]
  simp only [Nat.not_lt.mpr hl,ite_false,hs,ite_true,rank,dite_true,true_and]

theorem eval_lookup_inv (env : LeafEnv) {a : Nat}
    (ha : a < 4096) (ok : lookup 1 a 0 0 < nodeBound)
    (rank : a < lookup 1 a 0 0) :
    nodeEval env (lookup 1 a 0 0) = (nodeEval env a)⁻¹ := by
  obtain ⟨hl,hs⟩ := lookup_args ha (by decide : 0 < 4096) (by decide : 0 < 4096) ok
  rw [nodeEval]
  simp only [Nat.not_lt.mpr hl,ite_false,hs,ite_true,rank,dite_true,show ¬ (1:Nat)=0 by decide]

theorem eval_lookup_skeleton (env : LeafEnv) {a b c : Nat}
    (ha : a < 4096) (hb : b < 4096) (hc : c < 4096)
    (ok : lookup 2 a b c < nodeBound) :
    nodeEval env (lookup 2 a b c) = env.a (code a) (code b) (code c) := by
  obtain ⟨hl,hs⟩ := lookup_args ha hb hc ok
  rw [nodeEval]
  simp only [Nat.not_lt.mpr hl,ite_false,hs,ite_true,
    show ¬ (2:Nat)=0 by decide, show ¬ (2:Nat)=1 by decide]

theorem eval_lookup_exponent (env : LeafEnv) {a b : Nat}
    (ha : a < 4096) (hb : b < 4096) (ok : lookup 3 a b 0 < nodeBound) :
    nodeEval env (lookup 3 a b 0) = env.b (code a) (code b) := by
  obtain ⟨hl,hs⟩ := lookup_args ha hb (by decide : 0 < 4096) ok
  rw [nodeEval]
  simp only [Nat.not_lt.mpr hl,ite_false,hs,ite_true,
    show ¬ (3:Nat)=0 by decide, show ¬ (3:Nat)=1 by decide, show ¬ (3:Nat)=2 by decide]

#print axioms eval_lookup_mul
#print axioms eval_lookup_inv
#print axioms eval_lookup_skeleton
#print axioms eval_lookup_exponent
end
end AK3.FactorBridge
