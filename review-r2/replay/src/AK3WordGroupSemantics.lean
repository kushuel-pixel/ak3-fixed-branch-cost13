import AK3LabelReplay
import Mathlib.Tactic.Group

namespace AK3.LabelReplay
open AK3.ParametricWord (rep)

def signed {G : Type*} [Group G] (f : Nat → G) (i : Int) : G :=
  if i<0 then (f i.natAbs)⁻¹ else f i.natAbs

def readGroup {G : Type*} [Group G] (f : Nat → G) : List Int → G
  | [] => 1
  | i::w => signed f i * readGroup f w

@[simp] theorem readGroup_append {G : Type*} [Group G] (f : Nat → G) (l r : List Int) :
    readGroup f (l++r) = readGroup f l * readGroup f r := by
  induction l with
  | nil => simp [readGroup]
  | cons a b ih => simp [readGroup,ih,mul_assoc]

theorem readGroup_repeat {G : Type*} [Group G] (f : Nat → G) (l : List Int) (n : Nat) :
    readGroup f (rep l n) = (readGroup f l)^n := by
  induction n with
  | zero => simp [rep,readGroup]
  | succ n ih => simp [rep,ih,pow_succ']

def denote {G : Type*} [Group G] (f : Nat → G) (u : Nat) (w : List Atom) : G :=
  readGroup f (word u w)

theorem denote_append {G : Type*} [Group G] (f : Nat → G) (u : Nat) (l r : List Atom) :
    denote f u (l++r) = denote f u l * denote f u r := by
  simp [denote,word_append]

theorem denote_lit {G : Type*} [Group G] (f : Nat → G) (u : Nat) (i : Int) (w : List Atom) :
    denote f u (.letter i::w) = signed f i * denote f u w := rfl

theorem denote_pow {G : Type*} [Group G] (f : Nat → G) (u a b : Nat) (l r : List Atom) :
    denote f u (.power l a b::r) = (denote f u l)^(a*u+b)*denote f u r := by
  simp [denote,word,value,readGroup_repeat]

theorem replay_group {G : Type*} [Group G] (f : Nat → G) (u : Nat)
    (cert : Script) (l r : List Atom) (h : run cert l r = true) :
    denote f u l = denote f u r := congrArg (readGroup f) (run_sound cert l r h u)

/-- Two literal prefix checks imply the matching central cancellation
in any group. The prefix may itself contain unbounded repeated blocks. -/
theorem cancel_aligned {G : Type*} [Group G] (f : Nat → G) (u : Nat)
    (l r p x y : List Atom) (cl cr : Script)
    (hl : run cl l (p++x) = true) (hr : run cr r (p++y) = true) :
    (denote f u l)⁻¹ * denote f u r =
      (denote f u x)⁻¹ * denote f u y := by
  rw [replay_group f u cl l (p++x) hl, replay_group f u cr r (p++y) hr,
      denote_append, denote_append]
  group

#print axioms replay_group
#print axioms cancel_aligned
end AK3.LabelReplay
