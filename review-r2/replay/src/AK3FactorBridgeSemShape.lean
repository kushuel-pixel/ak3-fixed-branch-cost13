import AK3FactorBridgeSemRow
import AK3FactorBridgeInputDone
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding AK3.FactorLower
noncomputable section
set_option maxHeartbeats 2100000

private theorem left_tail (h : B) (v : Nat → Perm5) (i : Nat)
    (hs : shape i = true) :
    knownProd h v (route i).left = knownProd h v (route i).left.tail := by
  cases hl : (route i).left with
  | nil => rfl
  | cons t ts =>
    rcases t with ⟨g,k,j⟩
    simp only [shape,hl,Bool.and_eq_true,beq_iff_eq] at hs
    have h0 : g = 0 := hs.1.1.1
    have h2 : k = 2 := hs.1.1.2
    subst g
    subst k
    simp only [knownProd,List.tail_cons,termProd,atom,
      show decode (code 0) = 1 from decode_one,
      show ¬ (2:Nat)=0 by decide,show ¬ (2:Nat)=1 by decide,
      ite_false,ite_true,inv_one,one_mul,mul_one]

private theorem right_prepost (h : B) (v : Nat → Perm5) (i : Nat)
    (shapeOK : shape i = true) (cyc : (route i).cross ≠ 8) :
    knownProd h v (route i).right =
      knownProd h v (pre (route i)) * knownProd h v (post (route i)) := by
  have hs := (shape_data i shapeOK).2
  simp only [beq_false_of_ne cyc,Bool.false_eq_true,ite_false,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at hs
  have hn := hs.1.1.1
  have ht := hs.1.1.2
  have split : (route i).right = pre (route i) ++ [mid (route i)] ++ post (route i) := by
    unfold pre post mid
    rw [List.getElem?_eq_getElem hn]
    have hh := List.take_append_drop (route i).cross (route i).right
    rw [List.drop_eq_getElem_cons hn] at hh
    simpa only [List.append_assoc,List.singleton_append,Option.getD_some] using hh.symm
  conv => lhs; rw [split]
  simp only [knownProd,termProd_append]
  generalize he : mid (route i) = t at ht ⊢
  rcases t with ⟨g,k,j⟩
  change k = 3 at ht
  subst k
  simp only [termProd,atom,show ¬ (3:Nat)=0 by decide,show ¬ (3:Nat)=1 by decide,
    show ¬ (3:Nat)=2 by decide,ite_false,inv_one,mul_one,mul_inv_cancel]

theorem semanticRow_low (h : B) (v : Nat → Perm5) (i : Nat) (shapeOK : shape i = true)
    (low : (route i).cross = 8) : semanticRow h v (route i) = (1, lowValue h v i) := by
  unfold semanticRow semanticLeft semanticBase lowValue baseTerm
  dsimp only
  rw [ite_eq_left low,left_tail h v i shapeOK,inv_one,one_mul]
  rfl

theorem semanticRow_cycle (h : B) (v : Nat → Perm5) (i : Nat) (shapeOK : shape i = true)
    (cyc : (route i).cross ≠ 8) : semanticRow h v (route i) = coeffPair h v i := by
  unfold semanticRow semanticLeft semanticBase coeffPair baseTerm
  dsimp only
  rw [ite_eq_right cyc,left_tail h v i shapeOK,right_prepost h v i shapeOK cyc]
  rfl

theorem input_semantic_row (w : List Signed) (v : Array Nat) (r : Route) (edge : r.edge < 60)
    (ll : termLiterals r.left) (rl : termLiterals r.right)
    (pl : termLiterals (pre r)) (ml : (mid r).1 < 60) :
    let env := packedEnv (packedSkeleton w) (packedPower w)
    SemPair env (takeRow v r) (semanticRow (liftedInput w) (regPerm env v) r) :=
  sem_row every_reverse _ _ (lifted_input_leaves w) v r edge ll rl pl ml

#print axioms semanticRow_low
#print axioms semanticRow_cycle
#print axioms input_semantic_row
end
end AK3.FactorBridge
