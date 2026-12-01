import AK3ParametricWordCore

namespace AK3.LabelReplay
open AK3.ParametricWord (rep rep_add rep_slide)

inductive Atom
  | letter (x : Int)
  | power (body : List Atom) (a b : Nat)
  deriving BEq, Repr

mutual
def value (t : Nat) : Atom → List Int
  | .letter x => [x]
  | .power w a b => rep (word t w) (a*t+b)
def word (t : Nat) : List Atom → List Int
  | [] => []
  | x::xs => value t x ++ word t xs
end

theorem word_append (t : Nat) (x y : List Atom) : word t (x++y) = word t x ++ word t y := by
  induction x with
  | nil => simp [word]
  | cons a b h => simp [word,h,List.append_assoc]

def emit (w : List Atom) (a b : Nat) : List Atom :=
  if a=0 then (List.replicate b w).flatten else [.power w a b]

theorem emit_sound (t : Nat) (w : List Atom) (a b : Nat) :
    word t (emit w a b) = rep (word t w) (a*t+b) := by
  by_cases h : a=0
  · subst a
    simp only [emit,ite_true,Nat.zero_mul,Nat.zero_add]
    induction b with
    | zero => rfl
    | succ b h => simp [List.replicate_succ,word_append,h,rep]
  · simp [emit,h,word,value]

theorem liftPower (t : Nat) (v w : List Atom) (a b : Nat) (h : word t v = word t w) :
    word t (emit v a b) = word t (emit w a b) := by
  rw [emit_sound,emit_sound,h]

theorem shift (t : Nat) (p w v tail : List Atom) (a b : Nat)
    (h : word t (p++w) = word t (v++p)) :
    word t (p ++ .power w a b :: tail) = word t (.power v a b :: (p++tail)) := by
  simp only [word_append,word,value] at *
  rw [← List.append_assoc, rep_slide h, List.append_assoc]

theorem expose (t : Nat) (w tail : List Atom) (a b : Nat) (k : 0<b) :
    word t (.power w a b :: tail) = word t (w ++ emit w a (b-1) ++ tail) := by
  have h : a*t+b = (a*t+(b-1))+1 := by omega
  simp only [word, value, word_append, emit_sound]
  conv => lhs; rw [h]
  simp [rep,List.append_assoc]

theorem common (t : Nat) (p a b : List Atom) (h : word t a = word t b) :
    word t (p++a) = word t (p++b) := by
  simp [word_append,h]

#print axioms shift
#print axioms expose

mutual
def eqA : Atom → Atom → Bool
  | .letter x, .letter y => x == y
  | .power x a b, .power y c d => (a == c) && (b == d) && eqW x y
  | _,_ => false
def eqW : List Atom → List Atom → Bool
  | [],[] => true
  | a::x,b::y => eqA a b && eqW x y
  | _,_ => false
end
mutual
theorem eqA_sound (x y : Atom) (h : eqA x y = true) : x=y := by
  cases x <;> cases y
  · simpa [eqA] using h
  · simp [eqA] at h
  · simp [eqA] at h
  · simp only [eqA,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,h⟩ := h
    congr 1
    exact eqW_sound _ _ h
theorem eqW_sound (x y : List Atom) (h : eqW x y = true) : x=y := by
  cases x <;> cases y
  · rfl
  · simp [eqW] at h
  · simp [eqW] at h
  · simp only [eqW,Bool.and_eq_true] at h
    rw [eqA_sound _ _ h.1,eqW_sound _ _ h.2]
end

theorem peel_prefix {t a b c d : Nat} (v w x y : List Atom)
    (h : word t v = word t w) (ha : c≤a) (hb : d≤b)
    (rest : word t (emit v (a-c) (b-d) ++ x) = word t y) :
    word t (.power v a b::x) = word t (.power w c d::y) := by
  have E : a*t+b = (c*t+d)+((a-c)*t+(b-d)) := by
    have P : c*t+(a-c)*t = a*t := by rw [← Nat.add_mul, Nat.add_sub_of_le ha]
    omega
  simp only [word_append,emit_sound] at rest
  simp only [word,value]
  rw [E,rep_add,List.append_assoc,rest,h]

inductive Script
  | done
  | skip (n : Nat) (tail : Script)
  | swap (tail : Script)
  | peel (tail : Script)
  | shift (k : Nat) (nextPow : List Atom) (prem tail : Script)
  | diff (prem tail : Script)

def run : Script → List Atom → List Atom → Bool
  | .done, l, r => l.isEmpty && r.isEmpty
  | .skip n tail, l,r =>
      eqW (l.take n) (r.take n) && run tail (l.drop n) (r.drop n)
  | .swap tail,l,r => run tail r l
  | .peel tail, .power w a b :: l,r =>
      (0 < b) && run tail (w ++ emit w a (b-1) ++ l) r
  | .shift n v prem tail,l,r =>
      match l.drop n with
      | .power w a b :: rest =>
          run prem (l.take n ++ w) (v ++ l.take n) &&
            run tail (.power v a b :: (l.take n ++ rest)) r
      | _ => false
  | .diff prem tail, .power v a b :: l, .power w c d :: r =>
      (c ≤ a && d ≤ b) && run prem v w &&
        run tail (emit v (a-c) (b-d) ++ l) r
  | _,_,_ => false

theorem run_sound (cert : Script) (l r : List Atom) (h : run cert l r = true) (t : Nat) :
    word t l = word t r := by
  induction cert generalizing l r with
  | done =>
    simp [run,List.isEmpty_iff] at h
    rw [h.1,h.2]
  | skip n tail ih =>
    simp only [run,Bool.and_eq_true] at h
    have p := eqW_sound _ _ h.1
    have q := ih _ _ h.2
    conv => lhs; rw [← List.take_append_drop n l,word_append,p,q]
    rw [← word_append,List.take_append_drop]
  | swap tail ih => exact (ih _ _ h).symm
  | peel tail ih =>
    cases l with
    | nil => simp [run] at h
    | cons i l =>
      cases i with
      | letter => simp [run] at h
      | power w a b =>
        simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
        exact (expose t w l a b h.1).trans (ih _ _ h.2)
  | shift n v prem tail ih₁ ih₂ =>
    simp only [run] at h
    cases hd : l.drop n with
    | nil => simp [hd] at h
    | cons a rest =>
      cases a with
      | letter => simp [hd] at h
      | power w a b =>
        simp only [hd,Bool.and_eq_true] at h
        have P := ih₁ _ _ h.1
        have Q := ih₂ _ _ h.2
        conv => lhs; rw [← List.take_append_drop n l,hd]
        exact (shift t (l.take n) w v rest a b P).trans Q
  | diff prem tail ih₁ ih₂ =>
    cases l with
    | nil => simp [run] at h
    | cons x l =>
      cases r with
      | nil => cases x <;> simp [run] at h
      | cons y r =>
        cases x <;> cases y <;> simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
        · contradiction
        · contradiction
        · contradiction
        · exact peel_prefix (t:=t) _ _ _ _ (ih₁ _ _ h.1.2) h.1.1.1 h.1.1.2 (ih₂ _ _ h.2)

#print axioms run_sound
end AK3.LabelReplay
