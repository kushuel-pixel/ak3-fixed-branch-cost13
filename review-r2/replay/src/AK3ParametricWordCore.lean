import Mathlib.Algebra.Group.Basic

namespace AK3.ParametricWord

/-- The actual parameter is t = u+5; constants below are evaluated at u=0.
Using naturals here forces the nonnegativity used by block peeling. -/
structure Affine where
  slope : Nat
  base : Nat

def Affine.eval (a : Affine) (u : Nat) : Nat := a.slope * u + a.base
def Affine.plus (a b : Affine) : Affine := ⟨a.slope+b.slope,a.base+b.base⟩
def zeroA : Affine := ⟨0,0⟩
def oneA : Affine := ⟨0,1⟩

@[simp] theorem eval_plus (a b : Affine) (u : Nat) :
    (a.plus b).eval u = a.eval u + b.eval u := by
  simp only [Affine.plus,Affine.eval]
  simp only [Nat.add_mul]
  omega

/-- Literal repetition, not free reduction. -/
def rep (w : List Int) : Nat → List Int
  | 0 => []
  | n+1 => w ++ rep w n

theorem rep_add (w : List Int) (a b : Nat) :
    rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a h => simp [Nat.succ_add,rep,h,List.append_assoc]

theorem rep_slide {p w v : List Int} (h : p ++ w = v ++ p) (k : Nat) :
    p ++ rep w k = rep v k ++ p := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep]
    rw [← List.append_assoc, h, List.append_assoc, ih, ← List.append_assoc]

inductive Expr where
  | lit (w : List Int)
  | cat (p q : Expr)
  | repeat (p : Expr) (n : Affine)

def eval (u : Nat) : Expr → List Int
  | .lit w => w
  | .cat p q => eval u p ++ eval u q
  | .repeat p n => rep (eval u p) (n.eval u)

infixr:64 " <.> " => Expr.cat

/-- An indexed certificate language. Its constructors describe the small
sound operations, not the strategy used to discover the certificate. -/
inductive Cert : Expr → Expr → Type
  | refl (a) : Cert a a
  | symm : Cert a b → Cert b a
  | trans : Cert a b → Cert b c → Cert a c
  | cat : Cert a b → Cert c d → Cert (a <.> c) (b <.> d)
  | repeat (n) : Cert a b → Cert (.repeat a n) (.repeat b n)
  | assoc (a b c) : Cert ((a <.> b) <.> c) (a <.> (b <.> c))
  | nilL (a) : Cert ((.lit []) <.> a) a
  | nilR (a) : Cert (a <.> (.lit [])) a
  | literal (v w) : Cert ((.lit v) <.> (.lit w)) (.lit (v++w))
  | zero (a) : Cert (.repeat a zeroA) (.lit [])
  | one (a) : Cert (.repeat a oneA) a
  | split (a x y) : Cert (.repeat a (x.plus y)) ((.repeat a x) <.> (.repeat a y))
  | slide (n) : Cert (p <.> w) (v <.> p) →
      Cert (p <.> (.repeat w n)) ((.repeat v n) <.> p)

theorem Cert.sound (c : Cert a b) (u : Nat) : eval u a = eval u b := by
  induction c with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | cat _ _ h k => simp only [eval,h,k]
  | «repeat» _ _ h => simp only [eval,h]
  | assoc => exact List.append_assoc _ _ _
  | nilL => rfl
  | nilR => exact List.append_nil _
  | literal => rfl
  | zero => simp [eval,zeroA,Affine.eval,rep]
  | one => simp [eval,oneA,Affine.eval,rep]
  | split => simp only [eval, eval_plus, rep_add]
  | slide _ _ h => exact rep_slide h _

/-- Cancellation of an already matched literal prefix is also uniform.
The checker never assumes equality from length or from a sampled exponent. -/
theorem cancel_prefix {p x y : Expr} (c : Cert (p <.> x) (p <.> y)) :
    ∀ u, eval u x = eval u y := by
  intro u
  have h := c.sound u
  change eval u p ++ eval u x = eval u p ++ eval u y at h
  generalize eval u p = w at h
  induction w with
  | nil => exact h
  | cons _ _ ih => exact ih (List.cons.inj h).2

theorem impossible_positive (t len : Nat) (upper : 3*len ≤ 4318+336*t)
    (lower : 4202+324*t ≤ len) : False := by omega
theorem impossible_negative (t len : Nat) (upper : 3*len ≤ 4486+336*t)
    (lower : 4366+324*t ≤ len) : False := by omega

#print axioms Cert.sound
#print axioms cancel_prefix
#print axioms impossible_positive
#print axioms impossible_negative
end AK3.ParametricWord
