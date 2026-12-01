import AK3FactorBridgeInputDone
import AK3FactorShortlistCoverage

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.FactorLower.Shortlist
open AK3.LabelReplay AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 800000

/-- Freely reduce on the two retained letters without touching the ignored exponent. -/
def reduceSkeleton : List Int → List Int
  | [] => []
  | a::w =>
    match reduceSkeleton w with
    | [] => [a]
    | b::v => if b = -a then v else a::b::v

theorem reduceSkeleton_reduced (w : List Int) (ok : ∀ a ∈ w, a ∈ alphabet) :
    Reduced (reduceSkeleton w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    have ha := ok a (List.mem_cons_self ..)
    have ht := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    unfold reduceSkeleton
    cases hw : reduceSkeleton w with
    | nil => simp [Reduced,ha]
    | cons b v =>
      rw [hw] at ht
      by_cases hb : b = -a
      · simpa only [hb,ite_true] using ht.2.2
      · simp only [hb,ite_false,Reduced,List.head?_cons,Option.some.injEq]
        exact ⟨ha,fun e => hb (Option.some.inj e),ht.1,ht.2⟩

theorem reduceSkeleton_length (w : List Int) : (reduceSkeleton w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold reduceSkeleton
    cases hw : reduceSkeleton w with
    | nil => simp
    | cons b v =>
      rw [hw] at ih
      simp only [List.length_cons] at ih
      change (if b = -a then v else a::b::v).length ≤ (a::w).length
      split <;> simp only [List.length_cons] <;> omega

private theorem intSigned_inverse {G : Type*} [Group G] (f : Nat → G) (a : Int)
    (ha : a ≠ 0) : signed f a * signed f (-a) = 1 := by
  unfold signed
  rw [Int.natAbs_neg]
  by_cases h : a < 0
  · rw [ite_eq_left h,ite_eq_right (show ¬ -a < 0 by omega)]
    exact inv_mul_cancel _
  · rw [ite_eq_right h,ite_eq_left (show -a < 0 by omega)]
    exact mul_inv_cancel _

theorem reduceSkeleton_read {G : Type*} [Group G] (f : Nat → G) (w : List Int)
    (nz : ∀ z ∈ w, z ≠ 0) :
    readGroup f (reduceSkeleton w) = readGroup f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a ≠ 0 := nz a (List.mem_cons_self ..)
    have ht := ih (fun z hz => nz z (List.mem_cons_of_mem _ hz))
    unfold reduceSkeleton
    cases hw : reduceSkeleton w with
    | nil =>
      rw [hw] at ht
      change signed f a * 1 = signed f a * readGroup f w
      rw [← ht]
      rfl
    | cons b v =>
      rw [hw] at ht
      change readGroup f (if b = -a then v else a::b::v) = readGroup f (a::w)
      by_cases hb : b = -a
      · rw [ite_eq_left hb]
        rw [readGroup,← ht,readGroup,hb,← mul_assoc,intSigned_inverse f a ha,one_mul]
      · rw [ite_eq_right hb]
        change signed f a * readGroup f (b::v) = signed f a * readGroup f w
        rw [ht]

private theorem readW_group {G : Type} [Group G] (assign : Fin 8 → G) (w : List Int) :
    readW (groupOps G) assign w =
      readGroup (fun n => assign ⟨(n-1)%8,Nat.mod_lt _ (by decide)⟩) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [readW,groupOps,readGroup,signed,List.foldr_cons] at ih ⊢
    rw [ih]

theorem packedEnv_reduce (w : List Int) (n : Nat) (nz : ∀ z ∈ w, z ≠ 0) :
    packedEnv (reduceSkeleton w) n = packedEnv w n := by
  unfold packedEnv
  congr 1
  funext a b t
  let assign : Fin 8 → Perm5 := fun z =>
     if z.val = 0 then decode a else if z.val = 5 then decode b else 1
  have he : readW (groupOps Perm5) assign (reduceSkeleton w) =
      readW (groupOps Perm5) assign w := by
    rw [readW_group assign (reduceSkeleton w), readW_group assign w]
    exact reduceSkeleton_read _ w nz
  exact congrArg (fun g : Perm5 => g * decode t * g⁻¹) he

private theorem skeleton_alpha (w : List Signed) :
    ∀ a ∈ packedSkeleton w, a ∈ alphabet := by
  intro a ha
  obtain ⟨⟨l,p⟩,h,he⟩ := List.mem_map.mp ha
  have hn : l ≠ .middle := by
    simpa only [bne_iff_ne] using (List.mem_filter.mp h).2
  subst a
  cases l <;> cases p <;> first | contradiction | decide

def reducedInput (w : List Signed) : List Int := reduceSkeleton (packedSkeleton w)

theorem reducedInput_reduced (w : List Signed) : Reduced (reducedInput w) :=
  reduceSkeleton_reduced _ (skeleton_alpha w)

theorem reducedInput_length (w : List Signed) : (reducedInput w).length ≤ (skeleton w).length := by
  simpa only [reducedInput,packedSkeleton,List.length_map] using reduceSkeleton_length (packedSkeleton w)

theorem packedPower_bound (w : List Signed) : packedPower w < 30 := by
  have p0 := Int.emod_nonneg (middleSum w) (by decide : (30 : ℤ) ≠ 0)
  have p1 := Int.emod_lt_of_pos (middleSum w) (by decide : (0 : ℤ) < 30)
  unfold packedPower
  omega

theorem reduced_input_leaves (w : List Signed) :
    LeafOK (packedEnv (reducedInput w) (packedPower w)) (liftedInput w) := by
  have nz : ∀ z ∈ packedSkeleton w, z ≠ 0 := by
    intro z hz h
    subst z
    exact (show ¬ (0 : Int) ∈ alphabet by decide) (skeleton_alpha w 0 hz)
  rw [reducedInput,packedEnv_reduce _ _ nz]
  exact lifted_input_leaves w

#print axioms reduced_input_leaves
#print axioms reducedInput_length
end
end AK3.FactorBridge
