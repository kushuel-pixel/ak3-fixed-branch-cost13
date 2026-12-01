import AK3FactorBridgeSymbolic

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

structure LeafEnv where
  a : Code → Code → Code → Perm5
  b : Code → Code → Perm5

def ev (env : LeafEnv) : Expr → Perm5
  | .lit c => decode c
  | .skeleton a b t => env.a a b t
  | .exponent a t => env.b a t
  | .mul l r => ev env l * ev env r
  | .inv x => (ev env x)⁻¹

@[simp] theorem ev_zero (env : LeafEnv) : ev env ez = 1 := decode_one

private theorem code0 (a : Code) (h : a.val = 0) : decode a = 1 := by
  have eq : a = code 0 := Fin.ext h
  rw [eq]
  exact decode_one

@[simp] theorem ev_mul (env : LeafEnv) (x y : Expr) :
    ev env (emul x y) = ev env x * ev env y := by
  cases x <;> cases y <;> simp only [emul,ev]
  all_goals
    split <;> rename_i h <;> simp only [ev,decode_mul]
    all_goals first | rfl | simp only [code0 _ h,one_mul,mul_one]

@[simp] theorem ev_inv (env : LeafEnv) (x : Expr) :
    ev env (einv x) = (ev env x)⁻¹ := by
  cases x <;> simp [einv,ev,decode_inv]

theorem ev_conj (env : LeafEnv) (x y : Expr) :
    ev env (econj x y) = ev env x * ev env y * (ev env x)⁻¹ := by
  simp [econj]

abbrev LeafOK (env : LeafEnv) (h : B) := ∀ i : Nat, ev env (qExpr i) = knownAt h i

private theorem ev_atom (env : LeafEnv) (h : B) (ok : LeafOK env h) (v : Nat → Expr)
    (k j : Nat) : ev env (knownExprAtom v k j) = atom h (ev env ∘ v) 1 1 k j := by
  by_cases h0 : k = 0
  · simp only [knownExprAtom,atom,h0,ite_true,ok]
  · by_cases h1 : k = 1
    · simp only [knownExprAtom,atom,h0,h1, show ¬ (1:Nat) = 0 from by decide,
        ite_true,ite_false,Function.comp_apply]
    · simp only [knownExprAtom,atom,h0,h1,ite_false,ite_self,ev_zero]

theorem ev_product (env : LeafEnv) (h : B) (ok : LeafOK env h) (v : Nat → Expr)
    (ts : List Term) : ev env (symProduct v ts) = knownProd h (ev env ∘ v) ts := by
  let op := fun (e : Expr) (t : Term) =>
      emul e (econj (.lit (code t.1)) (einv (knownExprAtom v t.2.1 t.2.2)))
  have fold (ts : List Term) (z : Expr) :
      ev env (ts.foldl op z) = ev env z * knownProd h (ev env ∘ v) ts := by
    induction ts generalizing z with
    | nil => simp [knownProd,termProd]
    | cons t ts ih =>
      rcases t with ⟨g,k,j⟩
      simp only [List.foldl_cons,ih,op,ev_mul,ev_conj,ev_inv,ev,ev_atom env h ok,
        knownProd,termProd,mul_assoc]
  have eq : symProduct v ts = ts.foldl op ez := rfl
  rw [eq,fold,ev_zero,one_mul]

#print axioms ev_product
end
end AK3.FactorBridge
