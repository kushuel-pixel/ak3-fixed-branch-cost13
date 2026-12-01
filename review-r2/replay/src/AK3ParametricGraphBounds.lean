import AK3ParametricWordCore

namespace AK3.ParametricGraphBounds

/-- The states may be oriented corridors, so forbidden reversals are represented
by absence of an edge. The costs may be lower bounds or upper scores. -/
inductive Walk {V : Type*} (edge : V → V → Int → Prop) : V → V → Int → Prop
  | nil (v) : Walk edge v v 0
  | cons (h : edge a b c) (tail : Walk edge b z w) : Walk edge a z (c+w)

theorem lower {V : Type*} {edge : V → V → Int → Prop} (p : V → Int)
    (step : ∀ a b c, edge a b c → p b ≤ p a + c)
    {a b cost} (path : Walk edge a b cost) : p b ≤ p a + cost := by
  induction path with
  | nil => omega
  | @cons a b c z w h _ ih =>
      have h' := step a b c h
      omega

theorem upper {V : Type*} {edge : V → V → Int → Prop} (p : V → Int)
    (step : ∀ a b c, edge a b c → p a + c ≤ p b)
    {a b cost} (path : Walk edge a b cost) : p a + cost ≤ p b := by
  induction path with
  | nil => omega
  | @cons a b c z w h _ ih =>
      have h' := step a b c h
      omega

/-- If marking length controls the length of the conjugator, a nonpositive
length-minus-marking score gives the upper bound needed in this family. -/
theorem upper_from_expansion (h image trace ends : Nat)
    (read : h ≤ trace) (cost : 4 * trace ≤ image)
    (equation : image ≤ h + ends) : 3*h ≤ ends := by omega

#print axioms lower
#print axioms upper
#print axioms upper_from_expansion
end AK3.ParametricGraphBounds
