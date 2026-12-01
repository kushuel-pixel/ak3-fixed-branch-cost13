import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

section
variable {ι G : Type*} [Group G]

/-- Two tuples related by one simultaneous conjugation read the same word
as conjugate elements; phase values cannot be chosen independently. -/
theorem residual_free_word_conjugate_read (f g : ι → G) (k : G)
    (h : ∀ i, g i = k * f i * k⁻¹) (w : FreeGroup ι) :
    FreeGroup.lift g w = k * FreeGroup.lift f w * k⁻¹ := by
  let ad : G →* G := {
    toFun := fun v => k*v*k⁻¹
    map_one' := by group
    map_mul' := by intros; group }
  have hh : FreeGroup.lift g = ad.comp (FreeGroup.lift f) := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [FreeGroup.lift_apply_of,MonoidHom.comp_apply,ad,MonoidHom.coe_mk,OneHom.coe_mk] using h i
  rw [hh]
  rfl

/-- The necessary conjugacy condition for a cycle which returns up to
conjugation of its tuple, rather than a literal return. -/
theorem residual_twisted_return_iff (k L R x : G) :
    (x = L*(k*x*k⁻¹)*R) ↔ x⁻¹ * (L*k) * x = R⁻¹*k := by
  constructor
  · intro h
    calc
      x⁻¹ * (L*k) * x = x⁻¹ * (L*(k*x*k⁻¹)*R) * R⁻¹*k := by group
      _ = _ := by rw [← h]; group
  · intro h
    calc
      x = x * (R⁻¹*k) * k⁻¹ * R := by group
      _ = _ := by rw [← h]; group

end
#print axioms residual_free_word_conjugate_read
#print axioms residual_twisted_return_iff
