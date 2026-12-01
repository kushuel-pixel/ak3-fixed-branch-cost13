import AK3HNNBoundary
import AK3ParametricGraphBounds
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace AK3.LabelReplay.Grounding

theorem twist_iterate {G : Type*} [Group G] (f : G →* G) (E R h : G)
    (twist : h = E * f h * R⁻¹) (n : Nat) :
    h = endPrefix f E n * iter f n h * (endPrefix f R n)⁻¹ := by
  induction n with
  | zero => simp [endPrefix, iter]
  | succ n ih =>
    change h = (E * f (endPrefix f E n)) * f (iter f n h) * (R * f (endPrefix f R n))⁻¹
    calc
      h = E * f h * R⁻¹ := twist
      _ = _ := by
        nth_rw 1 [ih]
        simp only [map_mul,map_inv,mul_inv_rev,mul_assoc]

theorem iterate_length_le {α : Type*} [DecidableEq α] (f : FreeGroup α →* FreeGroup α)
    (E R h : FreeGroup α) (twist : h = E * f h * R⁻¹) (n : Nat) :
    (iter f n h).norm ≤ h.norm + ((endPrefix f E n).norm + (endPrefix f R n).norm) := by
  have eq : iter f n h = (endPrefix f E n)⁻¹ * h * endPrefix f R n := by
    conv => rhs; rw [twist_iterate f E R h twist n]
    group
  rw [eq]
  have a := FreeGroup.norm_mul_le ((endPrefix f E n)⁻¹ * h) (endPrefix f R n)
  have b := FreeGroup.norm_mul_le ((endPrefix f E n)⁻¹) h
  simp only [FreeGroup.norm_inv_eq] at b
  omega

/-- Isolates the only two estimates needed from the labelled graphs. -/
theorem exclude_twist_of_bounds {α : Type*} [DecidableEq α] (f : FreeGroup α →* FreeGroup α)
    (E R : FreeGroup α) (hi lo : Nat)
    (ends : (endPrefix f E 8).norm + (endPrefix f R 8).norm ≤ hi)
    (expand : ∀ h, 4 * h.norm ≤ (iter f 8 h).norm)
    (far : ∀ g, lo ≤ (endPrefix f E 10 * iter f 10 g * (endPrefix f R 10)⁻¹).norm)
    (contradiction : hi < 3 * lo) :
    ∀ h, h ≠ E * f h * R⁻¹ := by
  intro h twist
  have upper := iterate_length_le f E R h twist 8
  have lower := far h
  rw [← twist_iterate f E R h twist 10] at lower
  have ex := expand h
  omega

#print axioms twist_iterate
#print axioms exclude_twist_of_bounds
end AK3.LabelReplay.Grounding
