import Mathlib.Tactic

namespace AK3.FactorLower
variable {G : Type*} [Group G]

def leftTotal (pairs : List (G × G)) : G := (pairs.map Prod.fst).prod
def rightTotal (pairs : List (G × G)) : G := (pairs.reverse.map Prod.snd).prod

def Returns : List (G × G) → G → G → Prop
  | [], x, y => x = y
  | (l,r)::xs, x, y => ∃ z, x = l*z*r ∧ Returns xs z y

theorem return_product (pairs : List (G × G)) (x y : G)
    (h : Returns pairs x y) : x = leftTotal pairs * y * rightTotal pairs := by
  induction pairs generalizing x with
  | nil =>
    change x = y at h
    simpa [leftTotal,rightTotal] using h
  | cons p ps ih =>
    rcases p with ⟨l,r⟩
    obtain ⟨z,hz,ht⟩ := h
    rw [hz, ih z ht]
    simp [leftTotal,rightTotal,mul_assoc]

theorem no_return_of_products (pairs : List (G × G))
    (hl : leftTotal pairs = 1) (hr : rightTotal pairs ≠ 1) (x : G) :
    ¬ Returns pairs x x := by
  intro h
  have he : x = x * rightTotal pairs := by
    simpa [hl] using return_product pairs x x h
  apply hr
  apply mul_left_cancel (a := x)
  simpa using he.symm

#print axioms no_return_of_products
end AK3.FactorLower
