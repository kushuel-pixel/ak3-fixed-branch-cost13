import AK3FactorThirdTags
namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 35000
set_option maxHeartbeats 1500000

def permFingerprint (a : Code) : Nat :=
  (p a 0).val + 5*(p a 1).val + 25*(p a 2).val + 125*(p a 3).val + 625*(p a 4).val

private theorem fp_inj (a : Code) : ∀ b : Code, permFingerprint a = permFingerprint b → a = b := by
  fin_cases a <;> decide +kernel

theorem decode_inj : Function.Injective decode := by
  intro a b h
  apply fp_inj a b
  have e (i : Fin 5) : p a i = p b i := congrArg (fun f : Perm5 => f i) h
  simp only [permFingerprint,e]

private theorem dm (a b : Code) : decode (packedOps.mul a b) = decode a * decode b := by
  rw [packed_ops_eq,decode_mul]
private theorem di (a : Code) : decode (packedOps.inv a) = (decode a)⁻¹ := by
  rw [packed_ops_eq,decode_inv]
private theorem d0 : decode packedOps.one = 1 := by
  rw [packed_ops_eq,decode_one]

def nextValue (l x r : Code) : Code :=
  packedOps.mul (packedOps.mul (packedOps.inv l) x) (packedOps.inv r)

def walkValue (ps : List (Code × Code)) (x : Code) : Code :=
  ps.foldl (fun v (l,r) => nextValue l v r) x

private theorem walk_step (l x r : Code) :
    decode x = decode l * decode (nextValue l x r) * decode r := by
  simp only [nextValue,dm,di]
  group

theorem walk_returns (ps : List (Code × Code)) (x : Code) :
    Returns (decodedPairs ps) (decode x) (decode (walkValue ps x)) := by
  induction ps generalizing x with
  | nil => rfl
  | cons h ps ih =>
    rcases h with ⟨l,r⟩
    exact ⟨decode (nextValue l x r),walk_step l x r,ih (nextValue l x r)⟩

private theorem dleft (ps : List (Code × Code)) (z : Code) :
    decode (ps.foldl (fun a q => packedOps.mul a q.1) z) =
      decode z * leftTotal (decodedPairs ps) := by
  induction ps generalizing z with
  | nil => simp [decodedPairs,leftTotal]
  | cons q qs ih =>
    simp only [List.foldl_cons,ih,dm,decodedPairs,leftTotal,List.map_cons,List.prod_cons]
    exact mul_assoc _ _ _

private theorem dright (ps : List (Code × Code)) (z : Code) :
    decode (ps.foldl (fun a q => packedOps.mul q.2 a) z) =
      rightTotal (decodedPairs ps) * decode z := by
  induction ps generalizing z with
  | nil => simp [decodedPairs,rightTotal]
  | cons q qs ih =>
    simp only [List.foldl_cons,ih,dm,decodedPairs,rightTotal,List.map_cons,List.reverse_cons,List.map_append,List.prod_append,List.prod_cons]
    exact (mul_assoc _ _ _).symm

theorem code_product_link (ps : List (Code × Code)) (x h : Code)
    (hv : walkValue ps x = conjugateCode h x) :
    tag (packedOps.mul (products ps).1 h) =
      tag (packedOps.mul (packedOps.inv (products ps).2) h) := by
  have HH : decode (products ps).1 = leftTotal (decodedPairs ps) := by simp only [products,dleft,d0,one_mul]
  have HR : decode (products ps).2 = rightTotal (decodedPairs ps) := by simp only [products,dright,d0,mul_one]
  have H := return_product (decodedPairs ps) (decode x) (decode (walkValue ps x)) (walk_returns ps x)
  rw [← HH,← HR,hv] at H
  simp only [conjugateCode,dm,di] at H
  have eqg : (decode x)⁻¹ * (decode (products ps).1 * decode h) * decode x =
      (decode (products ps).2)⁻¹ * decode h := by
    calc
      _ = (decode x)⁻¹ *
          (decode (products ps).1 * (decode h * decode x * (decode h)⁻¹) * decode (products ps).2) *
          (decode (products ps).2)⁻¹ * decode h := by group
      _ = _ := by rw [← H]; group
  have eqc : conjugateCode (packedOps.inv x) (packedOps.mul (products ps).1 h) =
      packedOps.mul (packedOps.inv (products ps).2) h := by
    apply decode_inj
    simpa only [conjugateCode,dm,di,inv_inv] using eqg
  exact (tag_invariant (packedOps.inv x) _).symm.trans (congrArg tag eqc)

#print axioms code_product_link
end AK3.FactorLower.Shortlist
