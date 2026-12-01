import AK3FactorThirdBatch
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev CutBucket := List (List Int) × Nat

def cutBucketRemaining (b : CutBucket) : List (List Int × Nat) :=
  (List.range b.1.length).flatMap fun i =>
    (List.range 5).filterMap fun k =>
      if cutBit b.2 i k then none else some (b.1[i]?.getD [],4+6*k)

theorem cutSlices_cover (b : CutBucket) (hb : b.1.length ≤ 60)
    (h : ∀ j < 3, checkSlice b.1 b.2 (20*j) 20 = true)
    (i : Nat) (hi : i < b.1.length) :
    checkWordCut (b.1[i]?.getD []) b.2 i = true := by
  have hj : i/20 < 3 := by omega
  have hm : i ∈ List.range' (20*(i/20)) 20 := by
    rw [List.mem_range']
    exact ⟨i%20,by omega,by omega⟩
  exact List.all_eq_true.mp (h (i/20) hj) i hm

theorem survivor_in_bucket (b : CutBucket) (hs : b.1.length ≤ 60)
    (cert : ∀ j < 3, checkSlice b.1 b.2 (20*j) 20 = true)
    (w : List Int) (hw : w ∈ b.1) (k : Nat) (hk : k < 5) (hp : third w (4+6*k) = true) :
    (w,4+6*k) ∈ cutBucketRemaining b := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
  have he' : b.1[i]?.getD [] = w := by simp [hi,he]
  have h := cutSlices_cover b hs cert i hi
  rw [he'] at h
  have hc : cutBit b.2 i k = false := by
    cases hbit : cutBit b.2 i k
    · rfl
    · have hf := check_word_sound w b.2 i h k hk hbit
      rw [hp] at hf
      contradiction
  unfold cutBucketRemaining
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_filterMap.mpr ⟨k,List.mem_range.mpr hk,by simp [hc,he']⟩

def cutRemaining (buckets : List CutBucket) : List (List Int × Nat) :=
  buckets.flatMap cutBucketRemaining

theorem full_cover (buckets : List CutBucket)
    (words : (buckets.flatMap Prod.fst) = shortCandidates)
    (cert : ∀ b ∈ buckets, b.1.length ≤ 60 ∧ ∀ j < 3, checkSlice b.1 b.2 (20*j) 20 = true)
    (w : List Int) (r : Nat) (red : Reduced w) (len : w.length ≤ 11)
    (range : r < 30) (h0 : first w r = true) (h1 : second w r = true) (h2 : third w r = true) :
    (w,r) ∈ cutRemaining buckets := by
  have ⟨hw,hr⟩ := first_two_bounded_cover w red len r h0 h1
  rw [← words] at hw
  obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨hs,hc⟩ := cert b hb
  let k := r/6
  have hk : k < 5 := by dsimp [k]; omega
  have eq : 4+6*k = r := by dsimp [k]; omega
  have h := survivor_in_bucket b hs hc w hw k hk (eq.symm ▸ h2)
  exact List.mem_flatMap.mpr ⟨b,hb,eq ▸ h⟩

#print axioms full_cover
end AK3.FactorLower.Shortlist
