import AK3FactorShortlistCheck

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def Reduced : List Int → Prop
  | [] => True
  | a::w => a ∈ alphabet ∧ w.head? ≠ some (-a) ∧ Reduced w

theorem allWords_cover (P : List Int → Bool) (pre base : List Int) (n : Nat)
    (h : allWords P base n = true) (len : pre.length ≤ n)
    (red : Reduced (pre ++ base)) : P (pre ++ base) = true := by
  induction pre using List.reverseRecOn generalizing base n with
  | nil => cases n <;> simp_all [allWords]
  | append_singleton pre a ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      have ha : a ∈ alphabet ∧ base.head? ≠ some (-a) := by
        have strip (u v : List Int) (hu : Reduced (u ++ v)) : Reduced v := by
          induction u with
          | nil => exact hu
          | cons b u ih => exact ih hu.2.2
        have hz : Reduced (a::base) :=
          strip pre (a::base) (by simpa [List.append_assoc] using red)
        exact ⟨hz.1,hz.2.1⟩
      simp only [allWords, Bool.and_eq_true] at h
      have hh := List.all_eq_true.mp h.2 a ha.1
      have hx : allWords P (a::base) n = true := by simpa [ha.2] using hh
      simpa [List.append_assoc] using ih (a::base) n hx (by simpa using len)
        (by simpa [List.append_assoc] using red)

theorem allWords_cover_top (P : List Int → Bool) (w : List Int) (n : Nat)
    (h : allWords P [] n = true) (len : w.length ≤ n)
    (red : Reduced w) : P w = true := by
  simpa using allWords_cover P w [] n h len (by simpa using red)

private theorem with_iff_mem (F S T : Nat → Bool) (r : Nat) :
    (r < 30 ∧ F (r%2) = true ∧ S (r%6) = true ∧ T r = true) ↔
    r ∈ residuesWith F S T := by
  have key (r : Nat) : r < 30 ↔
      ∃ p < 2, ∃ q ∈ [p,p+2,p+4], r ∈ [q,q+6,q+12,q+18,q+24] := by
    constructor
    · intro hr
      refine ⟨r%2,by omega,r%6,?_,?_⟩ <;> simp <;> omega
    · rintro ⟨p,hp,q,hq,hr⟩
      simp at hq hr
      omega
  unfold residuesWith
  simp only [List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨hr,h1,h2,h3⟩
    obtain ⟨p,hp,q,hq,hr⟩ := (key r).mp hr
    have hpp : r % 2 = p := by simp at hq hr; omega
    have hqq : r % 6 = q := by simp at hq hr; omega
    have h1' : F p = true := by rwa [← hpp]
    have h2' : S q = true := by rwa [← hqq]
    refine ⟨p,hp,?_⟩
    rw [ite_eq_left h1']
    apply List.mem_flatMap.mpr
    refine ⟨q,hq,?_⟩
    rw [ite_eq_left h2']
    exact List.mem_filter.mpr ⟨hr,h3⟩
  · rintro ⟨p,hp,hh⟩
    split at hh
    next h1 =>
      obtain ⟨q,hq,hs⟩ := List.mem_flatMap.mp hh
      split at hs
      next h2 =>
        obtain ⟨hr,ht⟩ := List.mem_filter.mp hs
        have hpp : r % 2 = p := by simp at hq hr; omega
        have hqq : r % 6 = q := by simp at hq hr; omega
        exact ⟨(key r).mpr ⟨p,hp,q,hq,hr⟩, hpp ▸ h1, hqq ▸ h2, ht⟩
      next => simp at hs
    next => simp at hh

def Passes (w : List Int) (r : Nat) : Prop :=
  r < 30 ∧ first w r = true ∧ second w r = true ∧
    third w r = true ∧ fourth w r = true ∧ fifth w r = true

theorem passes_iff_mem (w : List Int) (r : Nat) : Passes w r ↔ r ∈ residues w := by
  have h := with_iff_mem
    (fun p => test w p gates0 roots0 links0) (fun p => test w p gates1 roots1 links1)
    (lastThree w) r
  unfold Passes
  simpa only [first,second,residues,lastThree,Bool.and_eq_true,and_assoc] using h

theorem unique_from_tree
    (cert : allWords checkWord [] 11 = true)
    (w : List Int) (r : Nat) (len : w.length ≤ 11) (red : Reduced w) :
    Passes w r ↔ w = AK3.FactorLower.survivingSkeleton ∧ r = 4 := by
  rw [passes_iff_mem]
  have hw : residues w = expected w :=
    beq_iff_eq.mp (allWords_cover_top checkWord w 11 cert len red)
  rw [hw]
  unfold expected
  by_cases he : w = AK3.FactorLower.survivingSkeleton <;> simp [he]

#print axioms unique_from_tree
end AK3.FactorLower.Shortlist
