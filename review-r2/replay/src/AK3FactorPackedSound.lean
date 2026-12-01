import AK3FactorPackLemmas
namespace AK3.FactorWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def packedOps : Ops Code :=
  ⟨code 0,fun p q => code (slot packedTimes (60*p.val+q.val)),
    fun p => code (slot packedInv p.val)⟩

private theorem mul_table (p : Code) : ∀ q : Code, packedOps.mul p q = codeOps.mul p q := by
  fin_cases p <;> decide +kernel

theorem packed_ops_eq : packedOps = codeOps := by
  have invEq : ∀ p : Code, packedOps.inv p = codeOps.inv p := by decide +kernel
  have mulEq : packedOps.mul = codeOps.mul := funext fun p => funext (mul_table p)
  have oneEq : packedOps.one = codeOps.one := rfl
  cases h : packedOps
  cases h' : codeOps
  simp only [h,h'] at oneEq mulEq invEq ⊢
  congr
  exact funext invEq

def packedValue (O : Ops Code) (a : Fin 8 → Code) (s : Nat) (ins : Nat × Nat × Nat) : Code :=
  let (k,i,j) := ins
  if k=0 then a ⟨i%8,Nat.mod_lt _ (by decide)⟩
  else if k=1 then O.inv (a ⟨i%8,Nat.mod_lt _ (by decide)⟩)
  else if k=2 then O.mul (code (slot s i)) (code (slot s j))
  else if k=3 then O.inv (code (slot s i)) else O.one

def packedRun (O : Ops Code) (a : Fin 8 → Code) :
    Nat → Nat → List (Nat × Nat × Nat) → Nat
  | _,s,[] => s
  | n,s,ins::xs => packedRun O a (n+1) (addSlot s n (packedValue O a s ins).val) xs

private theorem run_sound (O : Ops Code) (hO : O.one = code 0) (a : Fin 8 → Code)
    (xs : List (Nat × Nat × Nat)) (v : Array Code) (s : Nat)
    (bound : s < 64^v.size)
    (slots : ∀ i, code (slot s i) = (v[i]?.getD O.one)) :
    ∀ i, code (slot (packedRun O a v.size s xs) i) =
      ((run O a v xs)[i]?.getD O.one) := by
  induction xs generalizing v s with
  | nil => exact slots
  | cons x xs ih =>
    obtain ⟨k,u,w⟩ := x
    let digit := packedValue O a s (k,u,w)
    let s' := addSlot s v.size digit.val
    have hSize : s'<64^(v.push digit).size := by
      rw [Array.size_push]
      exact addSlot_bound _ _ _ bound (lt_trans digit.isLt (by decide))
    have hs (i : Nat) : code (slot s' i) = ((v.push digit)[i]?.getD O.one) := by
      rw [Array.getElem?_push]
      by_cases hi : i < v.size
      · simp [hi, Nat.ne_of_lt hi, s', slot_before _ _ _ _ hi, slots]
      · by_cases hij : i = v.size
        · subst i
          simp [hi, s', slot_at _ _ _ bound (lt_trans digit.isLt (by decide)), code, Nat.mod_eq_of_lt digit.isLt]
        · have hab : v.size+1 ≤ i := by omega
          have hz : slot s' i = 0 := slot_above _ (v.size+1) _ (by simpa using hSize) hab
          simp [hi,hij,hz,hO]
    have hh := ih (v.push digit) s' hSize hs
    simp only [packedRun,run,Array.size_push]
    have hd : digit = (if k=0 then a ⟨u%8,Nat.mod_lt _ (by decide)⟩
      else if k=1 then O.inv (a ⟨u%8,Nat.mod_lt _ (by decide)⟩)
      else if k=2 then O.mul (v[u]?.getD O.one) (v[w]?.getD O.one)
      else if k=3 then O.inv (v[u]?.getD O.one) else O.one) := by
      simp only [digit,packedValue,slots]
    rw [← hd]
    simpa only [Array.size_push] using hh

def packedEval (a : Fin 8 → Code) : Code :=
  let t := packedRun packedOps a 0 0 program.toList
  packedOps.mul (packedOps.mul (code (slot t roots.1)) (code (slot t roots.2.1))) (code (slot t roots.2.2))

theorem packed_eval_eq (a : Fin 8 → Code) : packedEval a = evalProgram codeOps a := by
  have h := run_sound packedOps (by rfl) a program.toList #[] 0 (by decide) (fun i => by simp [slot,packedOps])
  unfold packedEval evalProgram evalWith
  have hh i : code (slot (packedRun packedOps a 0 0 program.toList) i) =
      ((run packedOps a #[] program.toList)[i]?.getD packedOps.one) := h i
  simp only [hh]
  rw [packed_ops_eq]

def packedSolve : Nat → (Fin 8 → Code) → Code
  | 0,_ => packedOps.one
  | n+1,a =>
    let r := readW packedOps a rWord
    packedOps.mul (packedOps.inv (packedEval a)) (packedOps.mul
      (packedOps.mul r (packedSolve n (shift packedOps a))) (packedOps.inv r))

private theorem solve_eq (n : Nat) (a : Fin 8 → Code) :
    packedSolve n a = solveEval codeOps n a := by
  induction n generalizing a with
  | zero => simp only [packedSolve,solveEval,packed_ops_eq]
  | succ n ih => simp only [packedSolve,solveEval,packed_eval_eq,ih,packed_ops_eq]

def packedComparison (n : Nat) : Code :=
  let a := assignment n
  let r := readW packedOps a rWord
  packedOps.mul (packedOps.mul (packedOps.mul r (packedSolve 8 (realShift packedOps a))) (packedOps.inv r))
    (packedOps.inv (packedSolve 8 a))

theorem packed_comparison_eq (n : Nat) : packedComparison n = comparisonCode n := by
  simp only [packedComparison,comparisonCode,cmpEval,solve_eq,packed_ops_eq]

def packedTarget (n : Nat) : Code := targetEval packedOps (assignment n)
theorem packed_target_eq (n : Nat) : packedTarget n = targetCode n := by
  simp only [packedTarget,targetCode,packed_ops_eq]

end AK3.FactorWitness
