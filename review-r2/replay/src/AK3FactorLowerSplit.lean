import AK3FactorLowerSound

namespace AK3.FactorLower
open AK3.FactorWitness

inductive Letter where
  | first | middle | last
  deriving DecidableEq

abbrev Signed := Letter × Bool
variable {G : Type*} [Group G]

def readLetters (f : Letter → G) (w : List Signed) : G :=
  w.foldr (fun (l,p) g => (if p then f l else (f l)⁻¹) * g) 1

def skeleton (w : List Signed) : List Signed := w.filter fun z => z.1 != .middle

def middleSum (w : List Signed) : ℤ :=
  w.foldr (fun (l,p) s => (if l = .middle then if p then 1 else -1 else 0) + s) 0

def splitAssignment (f : Letter → G) : Prop :=
  f .middle = 1 ∨ (f .first = 1 ∧ f .last = 1)

theorem read_erase_middle (f : Letter → G) (w : List Signed) (h : f .middle = 1) :
    readLetters f w = readLetters f (skeleton w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨l,p⟩
    cases l <;> cases p <;> simp [readLetters,skeleton] at ih ⊢ <;> simp [h,ih]

theorem read_as_middle_power (f : Letter → G) (w : List Signed)
    (h1 : f .first = 1) (h6 : f .last = 1) :
    readLetters f w = f .middle ^ middleSum w := by
  induction w with
  | nil => simp [readLetters,middleSum]
  | cons x xs ih =>
    rcases x with ⟨l,p⟩
    cases l <;> cases p <;>
      simp [readLetters,middleSum] at ih ⊢ <;>
      simp [h1,h6,ih,zpow_add]

theorem zpow_residue (g : G) (n : ℤ) (h : g ^ (30 : ℤ) = 1) :
    g ^ n = g ^ (n % 30) := by
  calc
    _ = g ^ (n % 30 + 30 * (n / 30)) := congrArg (fun z : ℤ => g ^ z) (Int.emod_add_mul_ediv n 30).symm
    _ = _ := by rw [zpow_add,zpow_mul,h,one_zpow,mul_one]

theorem read_split [DecidableEq G] (f : Letter → G) (w : List Signed)
    (h : splitAssignment f) (per : f .middle ^ (30 : ℤ) = 1) :
    readLetters f w =
      if f .middle = 1 then readLetters f (skeleton w)
      else f .middle ^ (middleSum w % 30) := by
  classical
  split_ifs with hm
  · exact read_erase_middle f w hm
  · rcases h with h|⟨h1,h6⟩
    · exact (hm h).elim
    · rw [read_as_middle_power f w h1 h6,zpow_residue _ _ per]

#print axioms read_split
end AK3.FactorLower
