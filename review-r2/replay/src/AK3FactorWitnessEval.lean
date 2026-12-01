import AK3FactorWitnessCore

namespace AK3.FactorWitness

def readW {G : Type} (O : Ops G) (f : Fin 8 → G) (w : List Int) : G :=
  w.foldr (fun i rest =>
    let v := f ⟨(i.natAbs-1)%8,Nat.mod_lt _ (by decide)⟩
    O.mul (if i<0 then O.inv v else v) rest) O.one

theorem readW_map {G H : Type} (O : Ops G) (P : Ops H)
    (f : G → H) (h : f O.one=P.one)
    (hm : ∀ x y, f (O.mul x y)=P.mul (f x) (f y))
    (hi : ∀ x, f (O.inv x)=P.inv (f x)) (a : Fin 8 → G) (w : List Int) :
    f (readW O a w) = readW P (f ∘ a) w := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    simp only [readW,List.foldr_cons,hm,Function.comp_apply] at ih ⊢
    split <;> simp [hi,ih]

def shift {G : Type} (O : Ops G) (a : Fin 8 → G) (i : Fin 8) : G :=
  if h : i.val+1<8 then a ⟨i.val+1,h⟩ else O.one

def realShift {G : Type} (O : Ops G) (a : Fin 8 → G) (i : Fin 8) : G :=
  if h : i.val+1<8 then a ⟨i.val+1,h⟩
    else O.mul (readW O a dWord) (readW O a fWord)

def solveEval {G : Type} (O : Ops G) : Nat → (Fin 8 → G) → G
  | 0,_ => O.one
  | n+1,a =>
    let r := readW O a rWord
    O.mul (O.inv (evalProgram O a)) (O.mul (O.mul r (solveEval O n (shift O a))) (O.inv r))

def cmpEval {G : Type} (O : Ops G) (a : Fin 8 → G) : G :=
  let r := readW O a rWord
  O.mul (O.mul (O.mul r (solveEval O 8 (realShift O a))) (O.inv r)) (O.inv (solveEval O 8 a))

def targetEval {G : Type} (O : Ops G) (a : Fin 8 → G) : G :=
  let h := readW O a conjugator
  O.mul (O.mul h (readW O a tWord)) (O.inv h)

def assignment (n : Nat) (i : Fin 8) : Code :=
  let (which,x,y,z) := indexPhases[n]?.getD (false,0,0,0)
  code (if i.val = (if which then 1 else 0) then x else
    if i.val = 3 then y else if i.val = (if which then 6 else 5) then z else 0)

def check (n : Nat) : Bool :=
  decide (cmpEval codeOps (assignment n) = targetEval codeOps (assignment n))


section Maps
variable {G H : Type} (O : Ops G) (P : Ops H) (f : G → H)
  (h1 : f O.one = P.one)
  (hm : ∀ x y, f (O.mul x y) = P.mul (f x) (f y))
  (hi : ∀ x, f (O.inv x) = P.inv (f x))
include h1 hm hi

theorem solveEval_map (n : Nat) (a : Fin 8 → G) :
    f (solveEval O n a) = solveEval P n (f ∘ a) := by
  induction n generalizing a with
  | zero => exact h1
  | succ n ih =>
    have hs : f ∘ shift O a = shift P (f ∘ a) := by
      funext i
      simp only [shift,Function.comp_apply]
      split <;> simp [h1]
    simp only [solveEval,hm,hi,readW_map O P f h1 hm hi,
      eval_map O P f h1 hm hi,ih,hs]

theorem cmpEval_map (a : Fin 8 → G) :
    f (cmpEval O a) = cmpEval P (f ∘ a) := by
  have hs : f ∘ realShift O a = realShift P (f ∘ a) := by
    funext i
    simp only [realShift,Function.comp_apply]
    split
    · rfl
    · simp only [hm,readW_map O P f h1 hm hi]
  simp only [cmpEval,hm,hi,readW_map O P f h1 hm hi,
    solveEval_map O P f h1 hm hi,hs]

theorem targetEval_map (a : Fin 8 → G) :
    f (targetEval O a) = targetEval P (f ∘ a) := by
  simp only [targetEval,hm,hi,readW_map O P f h1 hm hi]

end Maps

def comparisonCode (n : Nat) := cmpEval codeOps (assignment n)
def targetCode (n : Nat) := targetEval codeOps (assignment n)

/-- One common compressed program is evaluated for all 106 phases. -/
theorem numeric_witness : ∀ n : Fin 106, 2 ≤ n.val → comparisonCode n = targetCode n := by
  native_decide

theorem witness_as_permutations (n : Fin 106) (hn : 2 ≤ n.val) :
    cmpEval (groupOps Perm5) (decode ∘ assignment n) =
      targetEval (groupOps Perm5) (decode ∘ assignment n) := by
  have h := congrArg decode (numeric_witness n hn)
  change decode (cmpEval codeOps (assignment n)) = decode (targetEval codeOps (assignment n)) at h
  rwa [cmpEval_map codeOps (groupOps Perm5) decode decode_one decode_mul decode_inv,
    targetEval_map codeOps (groupOps Perm5) decode decode_one decode_mul decode_inv] at h

theorem phase_count : indexPhases.size = 106 := by decide +kernel
theorem conjugator_cost : (conjugator.filter (fun i => i.natAbs==1 || i.natAbs==6)).length = 12 := by
  decide +kernel

#print axioms witness_as_permutations
#print axioms conjugator_cost
end AK3.FactorWitness
