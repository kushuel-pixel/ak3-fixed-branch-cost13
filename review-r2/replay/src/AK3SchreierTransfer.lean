import AK3HNNBoundary
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Conj

namespace AK3.LabelReplay.Grounding.Schreier
open AK3.LabelReplay

abbrev Ambient := FreeGroup Bool
def x : Ambient := FreeGroup.of false
def y : Ambient := FreeGroup.of true
def letters (i : Nat) : Ambient := if i = 1 then x else y

def f : Ambient := readGroup letters [-1,2,2,2,1,-2,-2,-2,-2]
def r : Ambient := readGroup letters [1,1,-2,-2,-2,-2,-2,-1,2,2,2,2,2]
def e : Ambient := readGroup letters [1,1,-2,-1,2]
def indexed (i : Nat) : Ambient :=
  let k := (i : Int) - 2
  x ^ k * (y*x⁻¹) * x ^ (-k)

theorem fixedF : f*x = readGroup indexed F0 := by
  apply FreeGroup.toWord_injective
  decide +kernel
theorem fixedD : x^6*r*(x^7)⁻¹ = (indexed 9)⁻¹ * readGroup indexed D := by
  apply FreeGroup.toWord_injective
  decide +kernel
theorem fixedM : x⁻¹ * readGroup indexed M * x = readGroup indexed N := by
  apply FreeGroup.toWord_injective
  decide +kernel
theorem fixedR : x^3*r*(x^4)⁻¹ = denote indexed 0 edgeR := by
  apply FreeGroup.toWord_injective
  decide +kernel
theorem fixedE : x^3*e*(x^4)⁻¹ = denote indexed 0 edgeE := by
  apply FreeGroup.toWord_injective
  decide +kernel

def gj (j : Int) : Ambient := (readGroup indexed M)^j * x^7

theorem relator (j : Int) :
    f * gj j * r * (gj j)⁻¹ =
      readGroup indexed F0 * (readGroup indexed N)^j *
      (indexed 9)⁻¹ * readGroup indexed D * ((readGroup indexed M)^j)⁻¹ := by
  have hp : x⁻¹ * (readGroup indexed M)^j * x = (readGroup indexed N)^j := by
    simpa only [inv_inv,fixedM] using
      (conj_zpow (i:=j) (a:=x⁻¹) (b:=readGroup indexed M)).symm
  calc
    _ = (f*x) * (x⁻¹*(readGroup indexed M)^j*x) *
          (x^6*r*(x^7)⁻¹) * ((readGroup indexed M)^j)⁻¹ := by
          unfold gj
          group
    _ = _ := by rw [fixedF,hp,fixedD]; group

private theorem solve_letter {G : Type*} [Group G] (a b c : G) :
    a * b⁻¹ * c = 1 ↔ b = c * a := by
  constructor
  · intro h
    calc
      b = c * (a*b⁻¹*c)⁻¹ * a := by group
      _ = c*a := by simp [h]
  · intro h
    rw [h]
    group

theorem mapped_relator_iff {G : Type*} [Group G] (H : Ambient →* G) (j : Int) :
    H (f * gj j * r * (gj j)⁻¹) = 1 ↔
      H (indexed 9) = H (readGroup indexed D) * (H (readGroup indexed M)^j)⁻¹ *
        H (readGroup indexed F0) * H (readGroup indexed N)^j := by
  rw [relator]
  simp only [map_mul,map_inv,map_zpow]
  rw [show H (readGroup indexed F0) * H (readGroup indexed N)^j *
    (H (indexed 9))⁻¹ * H (readGroup indexed D) * (H (readGroup indexed M)^j)⁻¹ =
    (H (readGroup indexed F0) * H (readGroup indexed N)^j) *
    (H (indexed 9))⁻¹ * (H (readGroup indexed D) * (H (readGroup indexed M)^j)⁻¹)
      by simp only [mul_assoc], solve_letter]
  simp only [mul_assoc]

def expOf (pos : Bool) (u : Nat) : Int :=
  if pos then ((u+17 : Nat) : Int) else -((u+17 : Nat) : Int)

theorem lastImage_matches {G : Type*} [Group G] (b : Nat → G) (pos : Bool) (u : Nat) :
    lastImage b pos u = readGroup b D * ((readGroup b M) ^ expOf pos u)⁻¹ *
      readGroup b F0 * (readGroup b N) ^ expOf pos u := by
  cases pos <;> simp only [lastImage,expOf,Bool.false_eq_true,ite_false,ite_true,zpow_neg,zpow_natCast,inv_inv,inv_pow]

#print axioms mapped_relator_iff
#print axioms lastImage_matches

#print axioms fixedF
#print axioms fixedD
#print axioms fixedM
#print axioms fixedR
#print axioms fixedE
#print axioms relator
end AK3.LabelReplay.Grounding.Schreier
