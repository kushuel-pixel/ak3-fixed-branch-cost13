import AK3FactorBridgeFirstReturn
import AK3FactorThirdLinkMath
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.FactorLower.Shortlist AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 1800000

theorem lift_in_codes (a : Fin 8 → Code) (w : B) :
    ∃ z : Code, decode z = liftArray a w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨code 0,decode_one.trans (map_one _).symm⟩
  | of i => exact ⟨a i,(lift_gen a i).symm⟩
  | inv_of i _ =>
    refine ⟨codeOps.inv (a i),?_⟩
    rw [decode_inv,map_inv,lift_gen]
  | mul x y hx hy =>
    obtain ⟨a,hx⟩ := hx
    obtain ⟨b,hy⟩ := hy
    exact ⟨codeOps.mul a b,by rw [decode_mul,hx,hy,map_mul]⟩

theorem low_in_codes (d : B) (i : Nat) :
    ∃ z : Code, decode z = actualLow d i :=
  lift_in_codes _ _

def phases : List (Code × Code) → Code → List Code
  | [],_ => []
  | (l,r)::ps,x => x :: phases ps (nextValue l x r)

private theorem modVal (a : Code) : code a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

private theorem step_sound (l r x y : Code)
    (h : decode x = decode l * decode y * decode r) :
    nextValue l x r = y := by
  apply decode_inj
  simp only [nextValue,packed_ops_eq,decode_mul,decode_inv,h]
  group

theorem trace_result (ps : List (Code × Code)) (x : Code) (i s : Nat)
    (bound : s < 64^i) :
    (trace ps x i s).1 = walkValue ps x ∧
    ∀ j z, (phases ps x)[j]? = some z → slot (trace ps x i s).2 (i+j) = z.val := by
  have keepSlots (ps : List (Code × Code)) (x : Code) (i s j : Nat) (h : j < i) :
      slot (trace ps x i s).2 j = slot s j := by
    induction ps generalizing x i s with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨l,r⟩
      simp only [trace]
      rw [ih _ (i+1) _ (by omega),slot_before _ _ _ _ h]
  induction ps generalizing x i s with
  | nil =>
    refine ⟨rfl,?_⟩
    intro j z h
    simp [phases] at h
  | cons p ps ih =>
    rcases p with ⟨l,r⟩
    let a := addSlot s i x.val
    have hb : x.val < 64 := lt_trans x.isLt (by decide)
    have hh := ih (nextValue l x r) (i+1) a (addSlot_bound s i x.val bound hb)
    refine ⟨hh.1,?_⟩
    intro j z h
    cases j with
    | zero =>
      change some x = some z at h
      have ez : x = z := Option.some.inj h
      subst z
      simp only [trace,Nat.add_zero]
      rw [keepSlots _ _ (i+1) _ i (by omega),slot_at s i x.val bound hb]
    | succ j =>
      change (phases ps (nextValue l x r))[j]? = some z at h
      have ez := hh.2 j z h
      rw [show i+(j+1)=i+1+j by omega]
      exact ez

theorem code_run_4 (l₀ r₀ l₁ r₁ l₂ r₂ l₃ r₃ x₀ x₁ x₂ x₃ : Code)
    (e₀ : decode x₀ = decode l₀ * decode x₁ * decode r₀)
    (e₁ : decode x₁ = decode l₁ * decode x₂ * decode r₁)
    (e₂ : decode x₂ = decode l₂ * decode x₃ * decode r₂)
    (e₃ : decode x₃ = decode l₃ * decode x₀ * decode r₃) :
    let ps := [(l₀,r₀),(l₁,r₁),(l₂,r₂),(l₃,r₃)]
    walkValue ps x₀ = x₀ ∧ phases ps x₀ = [x₀,x₁,x₂,x₃] := by
  have h₀ := step_sound l₀ r₀ x₀ x₁ e₀
  have h₁ := step_sound l₁ r₁ x₁ x₂ e₁
  have h₂ := step_sound l₂ r₂ x₂ x₃ e₂
  have h₃ := step_sound l₃ r₃ x₃ x₀ e₃
  change _ ∧ _
  simp only [walkValue,List.foldl_cons,List.foldl_nil,phases,h₀,h₁,h₂,h₃,and_self]

private theorem decode_products (ps : List (Code × Code)) :
    decode (products ps).1 = leftTotal (decodedPairs ps) ∧
      decode (products ps).2 = rightTotal (decodedPairs ps) := by
  have dm (a b : Code) : decode (packedOps.mul a b) = decode a * decode b := by
    rw [packed_ops_eq,decode_mul]
  have d0 : decode packedOps.one = 1 := by rw [packed_ops_eq,decode_one]
  have dl (ps : List (Code × Code)) (z : Code) :
      decode (ps.foldl (fun a q => packedOps.mul a q.1) z) =
        decode z * leftTotal (decodedPairs ps) := by
    induction ps generalizing z with
    | nil => simp [decodedPairs,leftTotal]
    | cons q qs ih =>
      simp only [List.foldl_cons,ih,dm,decodedPairs,leftTotal,List.map_cons,List.prod_cons]
      exact mul_assoc _ _ _
  have dr (ps : List (Code × Code)) (z : Code) :
      decode (ps.foldl (fun a q => packedOps.mul q.2 a) z) =
        rightTotal (decodedPairs ps) * decode z := by
    induction ps generalizing z with
    | nil => simp [decodedPairs,rightTotal]
    | cons q qs ih =>
      simp only [List.foldl_cons,ih,dm,decodedPairs,rightTotal,List.map_cons,List.reverse_cons,
        List.map_append,List.prod_append,List.prod_cons]
      exact (mul_assoc _ _ _).symm
  exact ⟨by simp only [products,dl,d0,one_mul],by simp only [products,dr,d0,mul_one]⟩

theorem walk_closed_product (ps : List (Code × Code)) (x : Code)
    (closed : walkValue ps x = x) :
    conjugateCode (packedOps.inv x) (products ps).1 = packedOps.inv (products ps).2 := by
  apply decode_inj
  have h := return_product _ _ _ (walk_returns ps x)
  rw [closed,← (decode_products ps).1,← (decode_products ps).2] at h
  simp only [conjugateCode,packed_ops_eq,decode_mul,decode_inv,inv_inv]
  calc
    _ = (decode x)⁻¹ * (decode (products ps).1 * decode x * decode (products ps).2) *
        (decode (products ps).2)⁻¹ := by group
    _ = _ := by rw [← h,inv_mul_cancel,one_mul]

#print axioms trace_result
#print axioms walk_closed_product
end
end AK3.FactorBridge
