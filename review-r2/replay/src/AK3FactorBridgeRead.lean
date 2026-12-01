import AK3FactorBridgeRouteCheck
import AK3ThirdResidualSharedPhase

namespace AK3.FactorBridge
open AK3.FactorWitness
open AK3.LabelReplay AK3.LabelReplay.Grounding AK3.LabelReplay.Grounding.EndoLimit
open AK3.LabelReplay.Grounding.Schreier.Integer
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def liftArray (a : Fin 8 → Code) : B →* Perm5 := FreeGroup.lift (decode ∘ a)

theorem lift_gen (a : Fin 8 → Code) (i : Fin 8) :
    liftArray a (FreeGroup.of i) = decode (a i) := FreeGroup.lift_apply_of

private theorem groupWord (w : List Int) :
    readW (groupOps B) FreeGroup.of w = readGroup gen w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [readW,List.foldr_cons,groupOps,readGroup,signed] at ih ⊢
    rw [ih]
    rfl

theorem readWord (a : Fin 8 → Code) (w : List Int) :
    decode (readW codeOps a w) = liftArray a (readGroup gen w) := by
  have h1 := readW_map codeOps (groupOps Perm5) decode decode_one decode_mul decode_inv a w
  have h2 := readW_map (groupOps B) (groupOps Perm5) (liftArray a)
      (map_one _) (map_mul _) (map_inv _) FreeGroup.of w
  have hf : liftArray a ∘ (FreeGroup.of : Fin 8 → B) = decode ∘ a := funext (lift_gen a)
  rw [groupWord,hf] at h2
  exact h1.trans h2.symm

theorem shift_lift (a : Fin 8 → Code) :
    liftArray (AK3.FactorWitness.shift codeOps a) = (liftArray a).comp truncatedShift := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [AK3.FactorWitness.shift,codeOps,truncatedShift,gen,lift_gen] <;> exact decode_one

private theorem num0 : decode (code 0) = 1 := decode_one

theorem powers_sound (a : Fin 8 → Code) (h : erasesPowers a = true) :
    liftArray a (readGroup gen M) = 1 ∧ liftArray a (readGroup gen N) = 1 := by
  simp only [erasesPowers,Bool.and_eq_true,beq_iff_eq] at h
  rw [← readWord,← readWord,h.1,h.2,num0]
  exact ⟨rfl,rfl⟩

theorem last0_eval (a : Fin 8 → Code) :
    liftArray a (lastImageZ 0) =
      decode (codeOps.mul (readW codeOps a dWord) (readW codeOps a fWord)) := by
  rw [decode_mul,readWord,readWord]
  simp only [lastImageZ,zpow_zero,inv_one,mul_one,map_mul]
  rfl

theorem last_sound (a : Fin 8 → Code) (h : erasesLast a = true) :
    liftArray a (lastImageZ 0) = 1 := by
  simp only [erasesLast,beq_iff_eq] at h
  rw [last0_eval,h,num0]

theorem real_shift_lift (a : Fin 8 → Code) :
    liftArray (realShift codeOps a) = (liftArray a).comp (phiZ 0) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
    simp [realShift,phiZ,gen,lift_gen,last0_eval]

theorem edge_read (a : Fin 8 → Code) :
    decode (readW codeOps a rWord) = liftArray a edgeRB := by
  rw [readWord,← readR_fixed,groupWord]

theorem target_read (a : Fin 8 → Code) (h : B) :
    liftArray a (target h) =
       liftArray a h * decode (readW codeOps a tWord) * (liftArray a h)⁻¹ := by
  rw [readWord,← groupWord,readT_fixed]
  simp only [target,map_mul,map_inv]

#print axioms powers_sound
#print axioms real_shift_lift
#print axioms target_read
end
end AK3.FactorBridge
