import AK3TwistAssembly

namespace AK3.LabelReplay.Grounding

def twistStep {G : Type*} [Group G] (f : G →* G) (E R z : G) : G :=
  E * f z * R⁻¹

theorem twistSteps_eq {G : Type*} [Group G] (f : G →* G) (E R z : G) (n : Nat) :
    iter (twistStep f E R) n z =
      endPrefix f E n * iter f n z * (endPrefix f R n)⁻¹ := by
  induction n with
  | zero => simp [endPrefix,iter]
  | succ n ih =>
    change twistStep f E R (iter (twistStep f E R) n z) = _
    rw [ih]
    simp only [twistStep,endPrefix,iter,map_mul,map_inv,mul_inv_rev,mul_assoc]

/-- Equality at a later stage of the direct system suffices. The endomorphism
need not be injective: move the candidate along the twisted equation itself. -/
theorem twist_descends {G : Type*} [Group G] (f : G →* G) (E R z : G) (n : Nat)
    (later : iter f n z = iter f n (twistStep f E R z)) :
    ∃ h, h = E * f h * R⁻¹ := by
  let T := twistStep f E R
  refine ⟨iter T n z, ?_⟩
  change iter T n z = T (iter T n z)
  calc
    iter T n z = iter T n (T z) := by
      change iter (twistStep f E R) n z = iter (twistStep f E R) n (twistStep f E R z)
      rw [twistSteps_eq,twistSteps_eq,later]
    _ = T (iter T n z) := by
      change iter T n (iter T 1 z) = iter T 1 (iter T n z)
      rw [← iter_add,← iter_add,Nat.add_comm]

#print axioms twist_descends
end AK3.LabelReplay.Grounding
