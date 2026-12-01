import AK3SchreierModelZ
import Mathlib.GroupTheory.Perm.Basic

namespace AK3.PhiSplit
open AK3.LabelReplay AK3.LabelReplay.Grounding
open AK3.LabelReplay.Grounding.Schreier.Integer
noncomputable section
set_option maxHeartbeats 1000000

private def act : Equiv.Perm Bool →* MulAut (Bool → B) where
  toFun p :=
    { toFun := fun f i => f (p⁻¹ i)
      invFun := fun f i => f (p i)
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by ext f i; rfl
  map_mul' := by intro p q; ext f i; rfl

private abbrev G := SemidirectProduct (Bool → B) (Equiv.Perm Bool) act
private def put : (Bool → B) →* G := SemidirectProduct.inl
private def s : Equiv.Perm Bool := Equiv.swap false true
private def S : G := SemidirectProduct.inr s

private theorem swap_put (a : Bool → B) :
    S * put a * S⁻¹ = put (fun i => a (!i)) := by
  rw [S, put, ← map_inv, ← SemidirectProduct.inl_aut]
  congr 1
  funext i
  cases i <;> rfl

private def lo (i : Nat) : B := gen (i-1)
private def P (j : Int) : B := readGroup lo D * (readGroup lo M ^ j)⁻¹
private def hi (j : Int) (i : Nat) : B :=
  if i = 2 then gen 1 else if i = 4 then ((gen 1)⁻¹ * (P j)⁻¹ * gen 8 * gen 1)⁻¹ else 1
private def cell (j : Int) (i : Nat) (b : Bool) : B := if b then hi j i else lo i
private def send (j : Int) (i : Nat) : G :=
  if i = 1 then S else put (cell j i)
private def q (j : Int) : B →* G :=
  FreeGroup.lift (fun i : Fin 8 => send j (i.val+1))

private theorem q_gen (j : Int) (i : Nat) (h₁ : 1 ≤ i) (h₂ : i ≤ 8) :
    q j (gen i) = send j i := by
  unfold q gen
  rw [FreeGroup.lift_apply_of]
  have h : (i-1)%8 = i-1 := Nat.mod_eq_of_lt (by omega)
  change send j ((i - 1) % 8 + 1) = send j i
  rw [h,show i-1+1=i by omega]

private theorem q_read (j : Int) (w : List Int)
    (bounds : ∀ i ∈ w, 1 ≤ i.natAbs ∧ i.natAbs ≤ 8) :
    q j (readGroup gen w) = readGroup (send j) w := by
  induction w with
  | nil => simp [readGroup]
  | cons i w ih =>
    obtain ⟨a,b⟩ := bounds i (by simp)
    simp only [readGroup, map_mul, ih (fun k hk => bounds k (by simp [hk]))]
    simp only [signed]
    split <;> simp [q_gen j i.natAbs a b, map_inv]

private theorem q_D (j : Int) :
    q j (readGroup gen D) = put (readGroup (cell j) D) := by
  rw [q_read j D (by decide +kernel)]
  simp [D, readGroup, signed, send, ← map_inv, ← map_mul]

private theorem q_M (j : Int) :
    q j (readGroup gen M) = put (readGroup (cell j) M) := by
  rw [q_read j M (by decide +kernel)]
  simp [M, readGroup, signed, send, ← map_inv, ← map_mul]

private theorem q_F0 (j : Int) :
    q j (readGroup gen F0) =
      put (fun i => readGroup (cell j) [2,3,-4,-3,-2] (!i)) := by
  rw [q_read j F0 (by decide +kernel)]
  let a := readGroup (cell j) [2,3,-4,-3,-2]
  change _ = put (fun i => a (!i))
  rw [← swap_put]
  simp [F0, readGroup, signed, send, a, map_mul, map_inv]
  group

private theorem q_N (j : Int) :
    q j (readGroup gen N) =
      put (fun i => cell j 2 (!i) * (cell j 2 i)⁻¹) := by
  rw [q_read j N (by decide +kernel)]
  simp [N, readGroup, signed, send]
  rw [show S * (put (cell j 2) * (S⁻¹ * (put (cell j 2))⁻¹)) =
      (S * put (cell j 2) * S⁻¹) * (put (cell j 2))⁻¹ by group,
      swap_put, ← map_inv, ← map_mul]
  rfl

private def decoded (j : Int) : B →* (Bool → B) := FreeGroup.lift (fun i : Fin 8 =>
  if i.val=7 then
    readGroup (cell j) D * (readGroup (cell j) M ^ j)⁻¹ *
      (fun b => readGroup (cell j) [2,3,-4,-3,-2] (!b)) *
      (fun b => cell j 2 (!b) * (cell j 2 b)⁻¹) ^ j
  else cell j (i.val+2))

private theorem factor (j : Int) : (q j).comp (phiZ j) = put.comp (decoded j) := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, phiZ, decoded, FreeGroup.lift_apply_of]
  split
  · simp [lastImageZ,q_D,q_M,q_F0,q_N,map_mul,map_inv,map_zpow]
  · rw [q_gen j (i.val+2) (by omega) (by omega)]
    simp [send, show i.val+2 ≠ 1 by omega]

private theorem eval_read_false (j : Int) (w : List Int) :
    readGroup (cell j) w false = readGroup lo w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [readGroup, Pi.mul_apply, ih]
    unfold signed
    split <;> rfl

private theorem decoded_false (j : Int) (b : B) : decoded j b false = b := by
  have h : (Pi.evalMonoidHom (fun _ : Bool => B) false).comp (decoded j) = MonoidHom.id B := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.id_apply,
      decoded, FreeGroup.lift_apply_of]
    split
    · have hi7 : i = 7 := Fin.ext (by assumption)
      subst i
      simp [Pi.mul_apply, Pi.inv_apply, eval_read_false, cell, hi, lo,
        readGroup, signed, P, gen]
      group
    · simp [cell, lo, gen, Nat.mod_eq_of_lt i.isLt]
  exact DFunLike.congr_fun h b

theorem phiZ_injective (j : Int) : Function.Injective (phiZ j) := by
  intro a b e
  have hA : q j (phiZ j a) = put (decoded j a) := DFunLike.congr_fun (factor j) a
  have hB : q j (phiZ j b) = put (decoded j b) := DFunLike.congr_fun (factor j) b
  have hh : decoded j a = decoded j b := SemidirectProduct.inl_injective (hA.symm.trans ((congrArg (q j) e).trans hB))
  simpa only [decoded_false] using congrFun hh false

#print axioms phiZ_injective
end
end AK3.PhiSplit

