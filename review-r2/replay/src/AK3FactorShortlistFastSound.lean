import AK3FactorShortlistFast
import AK3FactorShortlistCoverage

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

private theorem power_eq (a : Code) (n : Nat) : twoPower a n = fastPower a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change packedOps.mul (twoPower a n) a = codeOps.mul (fastPower a n) a
    rw [packed_ops_eq,ih]

private theorem value_eq (w : List Int) (n s : Nat) (a : Array Code)
    (h : ∀ i, code (slot s i) = a[i]?.getD (code 0)) (g : Gate) :
    planValue w n s g = fastValue w n a g := by
  rcases g with ⟨k,i,j,t⟩
  simp only [planValue,fastValue,conjugateCode,fastConj,packed_ops_eq,h,power_eq]

private theorem push_slots (a : Array Code) (s : Nat) (c : Code)
    (hb : s < 64^a.size) (hs : ∀ i, code (slot s i) = a[i]?.getD (code 0)) :
    (addSlot s a.size c.val < 64^(a.push c).size) ∧
    ∀ i, code (slot (addSlot s a.size c.val) i) = (a.push c)[i]?.getD (code 0) := by
  have hc : c.val < 64 := lt_trans c.isLt (by decide)
  have h' : addSlot s a.size c.val < 64^(a.push c).size := by
    rw [Array.size_push]
    exact addSlot_bound _ _ _ hb hc
  refine ⟨h',fun i => ?_⟩
  rw [Array.getElem?_push]
  by_cases hi : i < a.size
  · simp [hi,Nat.ne_of_lt hi,slot_before _ _ _ _ hi,hs]
  · by_cases hij : i = a.size
    · subst i
      have h : code c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
      simp [slot_at _ _ _ hb hc,h]
    · have hab : a.size+1 ≤ i := by omega
      have hz := slot_above (addSlot s a.size c.val) (a.size+1) i (by simpa using h') hab
      simp [hi,hij,hz]

private theorem eval_eq (w : List Int) (n : Nat) (gs : List Gate)
    (a : Array Code) (s : Nat) (hb : s < 64^a.size)
    (hs : ∀ i, code (slot s i) = a[i]?.getD (code 0)) :
    ∀ i, code (slot (runPlan w n a.size s gs) i) = (fastEval w n a gs)[i]?.getD (code 0) := by
  induction gs generalizing a s with
  | nil => exact hs
  | cons g gs ih =>
    let c := fastValue w n a g
    have hg : planValue w n s g = c := value_eq w n s a hs g
    have ⟨hb',hs'⟩ := push_slots a s c hb hs
    simpa only [runPlan,fastEval,hg,Array.size_push] using ih _ _ hb' hs'

theorem pairs_eq (w : List Int) (n : Nat) (gs : List Gate) (rs : List Root) :
    readPairs w n gs rs = fastPairs w n gs rs := by
  have e := eval_eq w n gs #[] 0 (by decide) (fun i => by simp [slot])
  unfold readPairs fastPairs
  apply List.map_congr_left
  intro p _
  rcases p with ⟨i,j⟩
  exact Prod.ext (e i) (e j)

private theorem raw_slot (s : Nat) (a : Array Code) (j : Nat)
    (h : slot s j < 60) (hs : code (slot s j) = a[j]?.getD (code 0)) :
    slot s j = (a[j]?.getD (code 0)).val := by
  simpa only [code,Fin.val_mk,Nat.mod_eq_of_lt h] using congrArg Fin.val hs

private theorem trace_eq (ps : List (Code × Code)) (x : Code) (s : Nat) (a : Array Code)
    (hb : s < 64^a.size) (hr : ∀ j, slot s j < 60)
    (hs : ∀ j, code (slot s j) = a[j]?.getD (code 0)) :
    (trace ps x a.size s).1 = (fastStep ps x a).1 ∧
    ∀ i, slot (trace ps x a.size s).2 i = ((fastStep ps x a).2[i]?.getD (code 0)).val := by
  induction ps generalizing a s x with
  | nil => exact ⟨rfl,fun i => raw_slot s a i (hr i) (hs i)⟩
  | cons p ps ih =>
    rcases p with ⟨l,r⟩
    have ⟨hb',hs'⟩ := push_slots a s x hb hs
    have hr' : ∀ j, slot (addSlot s a.size x.val) j < 60 := by
      intro j
      by_cases hj : j < a.size
      · rw [slot_before _ _ _ _ hj]; exact hr j
      · by_cases hje : j = a.size
        · subst j
          rw [slot_at _ _ _ hb (lt_trans x.isLt (by decide))]
          exact x.isLt
        · have hja : a.size + 1 ≤ j := by omega
          rw [slot_above _ _ _ (by simpa using hb') hja]
          decide
    simpa only [trace,fastStep,packed_ops_eq,Array.size_push] using ih _ _ _ hb' hr' hs'

theorem test_eq (w : List Int) (n : Nat) (gs : List Gate) (rs : List Root) (ls : List Link) :
    test w n gs rs ls = fastTest w n gs rs ls := by
  unfold test fastTest
  rw [pairs_eq]
  generalize fastPairs w n gs rs = ps
  unfold testPairs products
  simp only [packed_ops_eq,conjugateCode,fastConj]
  congr 1
  apply congrArg (fun f : Nat → Bool => (List.range 60).any f)
  funext k
  unfold checkStart
  have h := trace_eq ps (code k) 0 #[] (by decide) (by intro j; simp [slot]) (by intro j; simp [slot])
  simp only [Array.size_empty] at h
  cases ht : trace ps (code k) 0 0 with
  | mk v s =>
    have hv : v = (fastStep ps (code k) #[]).1 := by simpa only [ht] using h.1
    have hs (i : Nat) : slot s i = ((fastStep ps (code k) #[]).2[i]?.getD (code 0)).val := by
      simpa only [ht] using h.2 i
    simp only [hv,hs]

theorem residues_eq (w : List Int) : residues w = fastResidues w := by
  have hT : lastThree w = fun r =>
      fastTest w r gates2 roots2 links2 && fastTest w r gates3 roots3 links3 &&
        fastTest w r gates4 roots4 links4 := by
    funext r
    simp only [lastThree,third,fourth,fifth,test_eq]
  simp only [residues,residuesWith,test_eq,hT,fastResidues]

theorem checkWord_eq (w : List Int) : checkWord w = fastWord w := by
  simp only [checkWord,fastWord,residues_eq]

theorem allWordsFast (w : List Int) (n : Nat) :
    allWords checkWord w n = allWords fastWord w n := by
  induction n generalizing w with
  | zero => exact checkWord_eq w
  | succ n ih => simp [allWords,checkWord_eq,ih]

#print axioms allWordsFast
end AK3.FactorLower.Shortlist
