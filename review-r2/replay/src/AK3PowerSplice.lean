import AK3ResidualReplay

namespace AK3.LabelReplay

theorem conjugate_power {G : Type*} [Group G] (a b : G) (n : Nat) :
    (a*b*a⁻¹)^n = a*b^n*a⁻¹ := by
  induction n with
  | zero => simp
  | succ n h =>
      rw [pow_succ,pow_succ,h]
      group

/-- A normalization certificate for the base can be lifted through an
arbitrary affine power, moving any conjugating stem to the outside. -/
theorem normalize_power {G : Type*} [Group G] (f : Nat→G) (u a b : Nat)
    (input stem core : List Atom)
    (h : denote f u input = denote f u stem * denote f u core * (denote f u stem)⁻¹) :
    denote f u [.power input a b] =
      denote f u stem * denote f u [.power core a b] * (denote f u stem)⁻¹ := by
  simp only [denote_pow, show denote f u [] = 1 by rfl, mul_one]
  rw [h,conjugate_power]

#print axioms normalize_power
end AK3.LabelReplay
