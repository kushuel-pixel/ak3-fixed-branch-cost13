import AK3PowerSplice

namespace AK3.LabelReplay
open AK3.ParametricWord (rep)

mutual
def oppositeAtom : Atom → Atom
  | .letter i => .letter (-i)
  | .power w a b => .power (opposite w) a b
def opposite : List Atom → List Atom
  | [] => []
  | x::xs => opposite xs ++ [oppositeAtom x]
end

mutual
def nonzeroAtom : Atom → Bool
  | .letter i => i != 0
  | .power w _ _ => nonzero w
def nonzero : List Atom → Bool
  | [] => true
  | x::xs => nonzeroAtom x && nonzero xs
end

theorem signed_opposite {G : Type*} [Group G] (f : Nat → G) (i : Int) (h : i ≠ 0) :
    signed f (-i) = (signed f i)⁻¹ := by
  have a := Int.natAbs_neg i
  rcases lt_or_gt_of_ne h with h | h
  · have k : ¬ -i < 0 := by omega
    simp only [signed,h,k,a,ite_true,ite_false,inv_inv]
  · have k : -i < 0 := by omega
    simp only [signed,not_lt_of_ge h.le,k,a,ite_true,ite_false]

mutual
theorem oppositeAtom_sound {G : Type*} [Group G] (f : Nat → G) (u : Nat)
    (a : Atom) (h : nonzeroAtom a = true) :
    denote f u [oppositeAtom a] = (denote f u [a])⁻¹ := by
  cases a with
  | letter i =>
    simp only [nonzeroAtom, bne_iff_ne] at h
    simpa only [oppositeAtom,denote_lit, show denote f u [] = 1 by rfl,mul_one] using
      signed_opposite f i (by simpa using h)
  | power w a b =>
    simp only [oppositeAtom,denote_pow,show denote f u [] = 1 by rfl,mul_one]
    rw [opposite_sound f u w h,inv_pow]
theorem opposite_sound {G : Type*} [Group G] (f : Nat → G) (u : Nat)
    (w : List Atom) (h : nonzero w = true) :
    denote f u (opposite w) = (denote f u w)⁻¹ := by
  cases w with
  | nil => simp [opposite,denote,word,readGroup]
  | cons a w =>
    have H : nonzeroAtom a = true ∧ nonzero w = true := by simpa only [nonzero,Bool.and_eq_true] using h
    rw [opposite,denote_append,opposite_sound f u w H.2,oppositeAtom_sound f u a H.1]
    have s := denote_append f u [a] w
    change denote f u (a::w) = _ at s
    rw [s,mul_inv_rev]
end

theorem emit_denote {G : Type*} [Group G] (f : Nat → G) (u a b : Nat) (w : List Atom) :
    denote f u (emit w a b) = denote f u w ^ (a*u+b) := by
  simp [denote,emit_sound,readGroup_repeat]

theorem mul_certificate {G : Type*} [Group G] (f : Nat → G) (u : Nat)
    (a b x y : List Atom) (cert : Script)
    (ha : nonzero a = true) (hx : nonzero x = true)
    (h : runResidual x y cert (opposite a) b = true) :
    denote f u a * denote f u b = denote f u (opposite x ++ y) := by
  simpa only [groupDiff, opposite_sound f u a ha, opposite_sound f u x hx,inv_inv,denote_append] using
    residual_sound f u cert (opposite a) b x y h

theorem power_certificate {G : Type*} [Group G] (f : Nat → G) (u a b : Nat)
    (w stem core : List Atom) (cert : Script)
    (hs : nonzero stem = true) (h : run cert w (stem ++ core ++ opposite stem) = true) :
    denote f u w ^ (a*u+b) = denote f u (stem ++ emit core a b ++ opposite stem) := by
  rw [replay_group f u cert w _ h]
  simp only [denote_append,opposite_sound f u stem hs,emit_denote,conjugate_power]

theorem map_denote {G H : Type*} [Group G] [Group H] (p : G →* H)
    (f : Nat → G) (u : Nat) (w : List Atom) :
    p (denote f u w) = denote (fun i => p (f i)) u w := by
  unfold denote
  induction (word u w) with
  | nil => simp [readGroup]
  | cons a w ih => simp [readGroup, signed, apply_ite p, ih]

theorem denote_single_pow {G : Type*} [Group G] (f : Nat → G) (u a b : Nat) (w : List Atom) :
    denote f u [.power w a b] = denote f u w ^ (a*u+b) := by
  simp only [denote_pow,show denote f u [] = 1 by rfl,mul_one]

end AK3.LabelReplay
