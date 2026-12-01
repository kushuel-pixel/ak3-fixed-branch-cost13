import AK3FactorWitnessData
import AK3SchreierModelZ
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option maxErrors 12
namespace AK3.FactorWitness
open AK3.LabelReplay AK3.LabelReplay.Grounding AK3.LabelReplay.Grounding.EndoLimit
open AK3.LabelReplay.Grounding.Schreier AK3.LabelReplay.Grounding.Schreier.Integer

structure Ops (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G

def groupOps (G : Type) [Group G] : Ops G := ⟨1,(·*·),Inv.inv⟩

abbrev Code := Fin 60
abbrev Perm5 := Equiv.Perm (Fin 5)

def code (n : Nat) : Code := ⟨n%60,Nat.mod_lt _ (by decide)⟩
def codeOps : Ops Code :=
  ⟨code 0, fun a b => code ((times[a.val]?.getD #[])[b.val]?.getD 0),
    fun a => code (inverse[a.val]?.getD 0)⟩

def p (n : Code) : Fin 5 → Fin 5 := perms[n.val]?.getD id
def pinv (n : Code) : Fin 5 → Fin 5 := permsInv[n.val]?.getD id

@[simp] theorem p_inv_p (n : Code) (i : Fin 5) : pinv n (p n i) = i := by
  exact (show ∀ n : Code, ∀ i : Fin 5, pinv n (p n i) = i by decide +kernel) n i
@[simp] theorem p_p_inv (n : Code) (i : Fin 5) : p n (pinv n i) = i := by
  exact (show ∀ n : Code, ∀ i : Fin 5, p n (pinv n i) = i by decide +kernel) n i

def decode (n : Code) : Perm5 := ⟨p n,pinv n,p_inv_p n,p_p_inv n⟩

theorem decode_one : decode codeOps.one = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

private theorem mul_rows_kernel (m : Code) :
    ∀ n : Code, ∀ i : Fin 5, p (codeOps.mul m n) i = p m (p n i) := by
  fin_cases m <;> decide +kernel

theorem decode_mul (m n : Code) : decode (codeOps.mul m n) = decode m * decode n := by
  apply Equiv.ext
  intro i
  change p (codeOps.mul m n) i = p m (p n i)
  exact mul_rows_kernel m n i

theorem decode_inv (n : Code) : decode (codeOps.inv n) = (decode n)⁻¹ := by
  apply Equiv.ext
  intro i
  change p (codeOps.inv n) i = pinv n i
  exact (show ∀ n : Code, ∀ i : Fin 5, p (codeOps.inv n) i = pinv n i by decide +kernel) n i

#print axioms p_inv_p
#print axioms p_p_inv
#print axioms decode_mul
#print axioms decode_inv
end AK3.FactorWitness
