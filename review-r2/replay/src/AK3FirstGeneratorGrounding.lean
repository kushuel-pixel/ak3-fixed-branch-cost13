import AK3WordGroupSemantics
import AK3ReadPos8
import AK3ReadNeg8
import Mathlib.GroupTheory.FreeGroup.Basic

namespace AK3.LabelReplay.Grounding
open AK3.LabelReplay

def F0 : List Int := [1,2,3,-4,-3,-2,-1]
def D : List Int := [-8,-7,-6,-5,4,5,6,7,8]
def M : List Int := [2,3,-2,-3]
def N : List Int := [1,2,-1,-2]
def shortF : List Int := [1,2,3,-4,-3,-1,-2]

def lastImage {G : Type*} [Group G] (f : Nat → G) (pos : Bool) (u : Nat) : G :=
  let n := u+17
  readGroup f D *
    (if pos then (readGroup f M)⁻¹ else readGroup f M)^n *
    readGroup f F0 *
    (if pos then readGroup f N else (readGroup f N)⁻¹)^n

private theorem cusp {G : Type*} [Group G] (f : Nat → G) :
    readGroup f F0 * readGroup f N = readGroup f shortF := by
  simp [F0,N,shortF,readGroup,signed]
  group


def invM : List Int := [3,2,-3,-2]
def invN : List Int := [2,1,-2,-1]

theorem invM_read {G : Type*} [Group G] (f : Nat → G) :
    readGroup f invM = (readGroup f M)⁻¹ := by
  simp [invM,M,readGroup,signed,mul_inv_rev,mul_assoc]
theorem invN_read {G : Type*} [Group G] (f : Nat → G) :
    readGroup f invN = (readGroup f N)⁻¹ := by
  simp [invN,N,readGroup,signed,mul_inv_rev,mul_assoc]

private theorem literal {G : Type*} [Group G] (f : Nat → G) (u : Nat) (w : List Int) :
    denote f u (w.map Atom.letter) = readGroup f w := by
  induction w with
  | nil => rfl
  | cons i w h => simp only [List.map_cons,denote_lit,h,readGroup]

theorem posSource {G : Type*} [Group G] (f : Nat → G) (u : Nat) :
    denote f u Pos8Route0Source = lastImage f true u := by
  change denote f u (D.map Atom.letter ++
      [.power (invM.map Atom.letter) 1 17] ++ shortF.map Atom.letter ++
      [.power (N.map Atom.letter) 1 16]) = _
  simp only [denote_append,denote_pow,literal,Nat.one_mul,invM_read,lastImage,ite_true]
  have h : u+17 = (u+16)+1 := by omega
  conv => rhs; rw [show (readGroup f N)^(u+17) =
    readGroup f N * (readGroup f N)^(u+16) by rw [h,pow_succ']]
  rw [← cusp]
  simp [denote,word,readGroup,mul_assoc]

theorem negSource {G : Type*} [Group G] (f : Nat → G) (u : Nat) :
    denote f u Neg8Route0Source = lastImage f false u := by
  change denote f u (D.map Atom.letter ++
      [.power (M.map Atom.letter) 1 17] ++ F0.map Atom.letter ++
      [.power (invN.map Atom.letter) 1 17]) = _
  simp only [denote_append,denote_pow,literal,invN_read,lastImage,Nat.one_mul, Bool.false_eq_true, ite_false]
  simp [denote,word,readGroup,mul_assoc]

abbrev B := FreeGroup (Fin 8)
def gen (i : Nat) : B := FreeGroup.of ⟨(i-1)%8, by omega⟩
def phi (pos : Bool) (u : Nat) : B →* B :=
  FreeGroup.lift (fun i : Fin 8 => if i.val=7 then lastImage gen pos u else gen (i.val+2))

theorem phi_shift (pos : Bool) (u i : Nat) (h₁ : 1≤i) (h₂ : i<8) :
    phi pos u (gen i) = gen (i+1) := by
  have h : (i-1)%8 = i-1 := Nat.mod_eq_of_lt (by omega)
  have j : (i-1)+1=i := by omega
  have k : i-1 ≠ 7 := by omega
  simp [gen,phi,h,j,k]
theorem phi_last (pos : Bool) (u : Nat) :
    phi pos u (gen 8) = lastImage gen pos u := by
  simp [gen,phi,show ((7 : Fin 8) : Nat) = 7 by rfl]

def iter {G : Type*} (f : G → G) : Nat → G → G
  | 0 => id
  | n+1 => fun h => f (iter f n h)

private theorem beforeLast (pos : Bool) (u m : Nat) (bound : m≤7) :
    iter (phi pos u) m (gen 1) = gen (1+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change phi pos u (iter (phi pos u) m (gen 1)) = _
    rw [ih (by omega)]
    rw [phi_shift pos u (1+m) (by omega) (by omega)]
    simp only [Nat.add_assoc]

theorem eighth (pos : Bool) (u : Nat) :
    iter (phi pos u) 8 (gen 1) = lastImage gen pos u := by
  change phi pos u (iter (phi pos u) 7 (gen 1)) = _
  rw [beforeLast pos u 7 (by decide)]
  exact phi_last pos u

theorem positive_grounded (u : Nat) :
    iter (phi true u) 8 (gen 1) =
      denote gen u (Pos8Read [0, 9, 27, 15]) := by
  rw [eighth,← posSource]
  exact congrArg (readGroup gen) (Pos8Route0Read u)

theorem negative_grounded (u : Nat) :
    iter (phi false u) 8 (gen 1) =
      denote gen u (Neg8Read [0, 9, 18, 15]) := by
  rw [eighth,← negSource]
  exact congrArg (readGroup gen) (Neg8Route0Read u)

#print axioms positive_grounded
#print axioms negative_grounded
end AK3.LabelReplay.Grounding
