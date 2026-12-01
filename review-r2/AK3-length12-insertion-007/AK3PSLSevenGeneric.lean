import AK3PSLSevenData
import AK3FactorBridgeBudgetEleven

namespace AK3.FactorBridge.PSLSeven
open AK3.FactorWitness AK3.FactorLower
open AK3.LabelReplay AK3.LabelReplay.Grounding
open AK3.LabelReplay.Grounding.Schreier AK3.LabelReplay.Grounding.Schreier.Integer
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.deprecated false

private def assign (i : Nat) (n : Nat) : P := row i ⟨(n-1)%8,by omega⟩
private def base (i : Nat) : B →* P := FreeGroup.lift (row i)
private def atPhase (i : Nat) : B →* P :=
  if i = 25 then (MulAut.conj tau).toMonoidHom.comp (base 0) else base i

private theorem read_eq (i : Nat) (w : List Int) :
    read i w = readGroup (assign i) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [read,readW,groupOps,List.foldr_cons,readGroup,signed] at ih ⊢
    rw [ih]
    rfl

private theorem base_gen (i : Nat) (n : Nat) : base i (gen n) = assign i n :=
  FreeGroup.lift_apply_of

private theorem base_read (i : Nat) (w : List Int) :
    base i (readGroup gen w) = read i w := by
  rw [read_eq]
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    simp only [readGroup,map_mul,ih]
    congr 1
    simp only [signed,apply_ite,map_inv,base_gen]
    by_cases hh : a < 0 <;> simp only [hh, if_true, if_false]

private theorem base_word (i : Nat) (w : List Int) :
    base i (readW (groupOps B) FreeGroup.of w) = read i w := by
  have e : readW (groupOps B) FreeGroup.of w = readGroup gen w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [readW,groupOps,List.foldr_cons,readGroup,signed] at ih ⊢
      rw [ih]
      rfl
  rw [e,base_read]

private theorem act_shift (i : Nat) (j : Int) (hi : i < 25) :
    (atPhase i).comp (phiZ j) = atPhase (i+1) := by
  have hne : i ≠ 25 := by omega
  have un := row_uniform ⟨i,hi⟩
  rw [atPhase,if_neg hne,erase_exponent _
    (show base i (readGroup gen M) = 1 by simpa only [base_read] using (show read i M = 1 from un.1))
    (show base i (readGroup gen N) = 1 by simpa only [base_read] using (show read i N = 1 from un.2))]
  apply FreeGroup.ext_hom
  intro k
  have hshift : (base i).comp (phiZ 0) (FreeGroup.of k) = realShift (groupOps P) (row i) k := by
    fin_cases k <;> simp [phiZ,lastImageZ,gen,base,realShift]
    change base i (readGroup gen D) * base i (readGroup gen F0) = read i dWord * read i fWord
    rw [base_read i D,base_read i F0]
    rfl
  rw [hshift]
  by_cases h : i+1 = 25
  · have h' : i = 24 := by omega
    subst i
    simpa [atPhase,base,MulAut.conj_apply] using shift_last k
  · have hb : i < 24 := by omega
    simpa [atPhase,h,base] using shift_row ⟨i,hb⟩ k

private def letters (i : Nat) : Letter → P
  | .first => row i 0
  | .middle => row i 1
  | .last => row i 5

private theorem pack_read (i : Nat) (w : List Signed) :
    readGroup (assign i) (w.map packLetter) = readLetters (letters i) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨l,s⟩
    cases l <;> cases s <;> simp only [List.map_cons,readGroup,readLetters,ih] <;> rfl

private theorem v_eval (i : Nat) (w : List Signed) (v : List Int) (hv : reducedInput w = v) :
    readLetters (letters i) (skeleton w) = read i v := by
  rw [← pack_read,← show packedSkeleton w = (skeleton w).map packLetter from rfl]
  have nz : ∀ z ∈ packedSkeleton w, z ≠ 0 := by
    intro z hz
    obtain ⟨⟨l,s⟩,_,rfl⟩ := List.mem_map.mp hz
    cases l <;> cases s <;> decide
  rw [← reduceSkeleton_read _ _ nz]
  change readGroup (assign i) (reducedInput w) = read i v
  rw [hv,read_eq]

private theorem residue12 (w : List Signed) (he : (inputResidue w).val % 6 = 4) :
    middleSum w % 12 = 4 ∨ middleSum w % 12 = 10 := by
  change (middleSum w % 30).toNat % 6 = 4 at he
  omega

private theorem power_read (i : Nat) (hi : i < 25) (w : List Signed) (u : Nat)
    (hu : middleSum w % 12 = (u : Int)) :
    row i 1 ^ middleSum w = row i 1 ^ u := by
  have hp : row i 1 ^ (12 : Int) = 1 := by
    exact_mod_cast row_pow ⟨i,hi⟩
  calc
    _ = row i 1 ^ (middleSum w % 12 + 12 * (middleSum w / 12)) :=
      congrArg (fun z : Int => row i 1 ^ z) (Int.emod_add_mul_ediv _ _).symm
    _ = _ := by rw [zpow_add,zpow_mul,hp,one_zpow,mul_one,hu,zpow_natCast]

def HFor (v : List Int) (i u : Nat) : P := row i 1 ^ u * read i v

private theorem skeleton_mid_zero (w : List Signed) : middleSum (skeleton w) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨l,s⟩
    cases l <;> cases s <;> simpa [skeleton,middleSum] using ih

private theorem h_read (i : Nat) (hi : i < 25) (w : List Signed) (u : Nat)
    (v : List Int) (hv : reducedInput w = v) (hu : middleSum w % 12 = (u : Int)) :
    atPhase i (liftedInput w) = HFor v i u := by
  have hb : i ≠ 25 := by omega
  rw [atPhase,if_neg hb,liftedInput,base_read,read_eq,pack_read]
  rcases row_split ⟨i,hi⟩ with h | ⟨h1,h6⟩
  · rw [read_erase_middle _ _ h,v_eval i w v hv]
    simp [HFor,h]
  · rw [read_as_middle_power _ _ h1 h6]
    change row i 1 ^ middleSum w = HFor v i u
    have he : read i v = 1 := by
      rw [← v_eval i w v hv, read_as_middle_power _ _ h1 h6]
      rw [skeleton_mid_zero,zpow_zero]
    rw [HFor,he,mul_one,power_read i hi w u hu]

private theorem r_read (i : Nat) (hi : i < 25) : atPhase i edgeRB = read i rWord := by
  rw [atPhase,if_neg (by omega),← readR_fixed,base_word]

private theorem t_read (i : Nat) (hi : i < 25) : atPhase i (shortDelta⁻¹) = read i tWord := by
  rw [atPhase,if_neg (by omega),← readT_fixed,base_word]

def aFor (v : List Int) (u i : Nat) : P := (HFor v i u * read i tWord * (HFor v i u)⁻¹)⁻¹ * read i rWord

def LFor (v : List Int) (u : Nat) : P := prod (aFor v u) 25 * tau

private theorem transport (j : Int) (d : B) (w : List Signed) (u : Nat)
    (v : List Int) (hv : reducedInput w = v) (hu : middleSum w % 12 = (u : Int))
    (sol : compareZ j d = target (liftedInput w)) (i : Nat) (hi : i < 25) :
    atPhase i d = aFor v u i * atPhase (i+1) d * (read i rWord)⁻¹ := by
  have e := congrArg (fun x => atPhase i x) sol
  simp only [compareZ,target,map_mul,map_inv] at e
  have ht := t_read i hi
  rw [map_inv] at ht
  have st := DFunLike.congr_fun (act_shift i j hi) d
  change atPhase i (phiZ j d) = atPhase (i+1) d at st
  rw [st,r_read i hi,ht,h_read i hi w u v hv hu] at e
  rw [aFor,← e]
  group

private theorem compose (j : Int) (d : B) (w : List Signed) (u : Nat)
    (v : List Int) (hv : reducedInput w = v) (hu : middleSum w % 12 = (u : Int))
    (sol : compareZ j d = target (liftedInput w)) (n : Nat) (hn : n ≤ 25) :
    atPhase 0 d = prod (aFor v u) n * atPhase n d * (prod (fun i => read i rWord) n)⁻¹ := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    calc
      _ = prod (aFor v u) n * atPhase n d * (prod (fun i => read i rWord) n)⁻¹ := ih (by omega)
      _ = _ := by
        rw [transport j d w u v hv hu sol n (by omega)]
        simp only [prod]
        group

private theorem loop_conj (j : Int) (d : B) (w : List Signed) (u : Nat)
    (v : List Int) (hv : reducedInput w = v) (hu : middleSum w % 12 = (u : Int))
    (sol : compareZ j d = target (liftedInput w)) :
    LFor v u = atPhase 0 d * Q * (atPhase 0 d)⁻¹ := by
  have p := compose j d w u v hv hu sol 25 (by decide)
  have e : atPhase 25 d = tau * atPhase 0 d * tau⁻¹ := by
    simp [atPhase,MulAut.conj_apply]
  rw [e] at p
  have h := congrArg (fun x : P => x * prod (fun i => read i rWord) 25 * tau * (atPhase 0 d)⁻¹) p
  change _ = (prod (aFor v u) 25 * (tau * atPhase 0 d * tau⁻¹) *
    (prod (fun i => read i rWord) 25)⁻¹) * prod (fun i => read i rWord) 25 * tau * (atPhase 0 d)⁻¹ at h
  have hh : prod (aFor v u) 25 * (tau * atPhase 0 d * tau⁻¹) *
      (prod (fun i => read i rWord) 25)⁻¹ * prod (fun i => read i rWord) 25 * tau *
      (atPhase 0 d)⁻¹ = LFor v u := by
    unfold LFor
    change _ = prod (aFor v u) 25 * tau
    group
  have hx : LFor v u = (atPhase 0 d * prod (fun i => read i rWord) 25 * tau) *
      (atPhase 0 d)⁻¹ := hh.symm.trans h.symm
  rw [mul_assoc (atPhase 0 d) (prod (fun i => read i rWord) 25) tau] at hx
  exact hx

private theorem force_sq (j : Int) (d : B) (w : List Signed) (u : Nat)
    (v : List Int) (hv : reducedInput w = v) (hu : middleSum w % 12 = (u : Int))
    (sol : compareZ j d = target (liftedInput w)) : LFor v u ^ (2 : Nat) = 1 := by
  rw [loop_conj j d w u v hv hu sol]
  calc
    _ = atPhase 0 d * Q ^ (2 : Nat) * (atPhase 0 d)⁻¹ := by simp only [pow_two]; group
    _ = 1 := by rw [q_sq]; group

theorem no_solution_of_two_squares (j : Int) (d : B) (w : List Signed) (v : List Int)
    (hv : reducedInput w = v) (hr : (inputResidue w).val % 6 = 4)
    (h4 : LFor v 4 ^ (2 : Nat) ≠ 1) (h10 : LFor v 10 ^ (2 : Nat) ≠ 1) :
    compareZ j d ≠ target (liftedInput w) := by
  intro sol
  rcases residue12 w hr with h | h
  · exact h4 (force_sq j d w 4 v hv h sol)
  · exact h10 (force_sq j d w 10 v hv h sol)

#print axioms no_solution_of_two_squares
end
end AK3.FactorBridge.PSLSeven

