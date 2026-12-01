import AK3EndoLimit
import Mathlib.GroupTheory.SemidirectProduct

namespace AK3.LabelReplay.Grounding.EndoLimit
noncomputable section

variable {G : Type} [Group G] (f : G →* G)

def shiftAction : Multiplicative ℤ →* MulAut (Limit f) where
  toFun a := (shift f) ^ a.toAdd
  map_one' := by change (shift f) ^ (0 : Int) = 1; simp
  map_mul' a b := by
    change (shift f) ^ (a.toAdd+b.toAdd) = (shift f)^a.toAdd * (shift f)^b.toAdd
    exact zpow_add _ _ _

abbrev SD := SemidirectProduct (Limit f) (Multiplicative ℤ) (shiftAction f)

def heightOne (g : G) : SD f :=
  SemidirectProduct.inl (atStage f 0 g) * SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem twoCoords (g : G) :
    (heightOne f g).left = atStage f 0 g ∧ (heightOne f g).right = Multiplicative.ofAdd 1 := by
  constructor
  · simp [heightOne,SemidirectProduct.mul_left]
  · simp [heightOne,SemidirectProduct.mul_right]

/-- Conjugacy of the two height-one images gives a base solution without
an injectivity hypothesis on the original endomorphism. -/
theorem conjugator_gives_base (E R : G) (q : SD f)
    (h : q * heightOne f R = heightOne f E * q) :
    ∃ z, z = E * f z * R⁻¹ := by
  let n : Int := -q.right.toAdd
  let k := q * heightOne f R ^ n
  have hk : k * heightOne f R = heightOne f E * k := by
    have c := (Commute.refl (heightOne f R)).zpow_left n
    dsimp only [k]
    calc
      _ = q * (heightOne f R ^ n * heightOne f R) := mul_assoc _ _ _
      _ = q * (heightOne f R * heightOne f R ^ n) := by rw [c.eq]
      _ = _ := by rw [← mul_assoc,h,mul_assoc]
  have hz : k.right = 1 := by
    change SemidirectProduct.rightHom k = 1
    dsimp only [k]
    rw [map_mul,map_zpow]
    change q.right * (heightOne f R).right ^ n = 1
    rw [(twoCoords f R).2]
    apply (Multiplicative.toAdd.injective)
    change q.right.toAdd + n * (1 : Int) = 0
    simp [n]
  have lhs := congrArg SemidirectProduct.left hk
  simp only [SemidirectProduct.mul_left,hz,(twoCoords f R).1,(twoCoords f E).1,
    (twoCoords f E).2,map_one,MulAut.one_apply] at lhs
  change k.left * atStage f 0 R =
    atStage f 0 E * (((shift f) ^ (1 : Int)) k.left) at lhs
  rw [zpow_one] at lhs
  apply base_solution f E R k.left
  calc
    k.left = (k.left * atStage f 0 R) * (atStage f 0 R)⁻¹ := by group
    _ = _ := by rw [lhs]

#print axioms conjugator_gives_base
end
end AK3.LabelReplay.Grounding.EndoLimit
