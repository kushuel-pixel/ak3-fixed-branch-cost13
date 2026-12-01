import AK3FactorThirdLinkPrefix
import AK3FactorThirdCover
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 36000
set_option maxHeartbeats 15000000

def checkLinkWord (w : List Int) (mask i : Nat) : Bool :=
  (List.range 5).all (fun k => if cutBit mask i k then fastLinkRejects w (4+6*k) else true)

def checkLinkSlice (ws : List (List Int)) (mask lo n : Nat) : Bool :=
  (List.range' lo n).all (fun i => checkLinkWord (ws[i]?.getD []) mask i)

theorem link_word_sound (w : List Int) (mask i : Nat)
    (h : checkLinkWord w mask i = true) (k : Nat) (hk : k < 5)
    (hc : cutBit mask i k = true) : third w (4+6*k) = false := by
  have hy := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  apply fastLinkRejects_sound
  simpa only [hc,ite_true] using hy

abbrev BothBucket := List (List Int) × Nat × Nat

def fuseBucket (b : BothBucket) : CutBucket := (b.1,b.2.1 ||| b.2.2)

def linkBucketOK (b : BothBucket) : Prop :=
    b.1.length ≤ 60 ∧ ∀ j < 3,
      checkSlice b.1 b.2.1 (20*j) 20 = true ∧ checkLinkSlice b.1 b.2.2 (20*j) 20 = true

theorem both_in_bucket (b : BothBucket) (cert : linkBucketOK b) (w : List Int)
    (hw : w ∈ b.1) (k : Nat) (hk : k < 5) (hp : third w (4+6*k) = true) :
    (w,4+6*k) ∈ cutBucketRemaining (fuseBucket b) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
  have he' : b.1[i]?.getD [] = w := by simp [hi,he]
  have h0 := cutSlices_cover (b.1,b.2.1) cert.1 (fun j hj => (cert.2 j hj).1) i hi
  change checkWordCut (b.1[i]?.getD []) b.2.1 i = true at h0
  rw [he'] at h0
  have hj : i/20 < 3 := by have h := cert.1; omega
  have hm : i ∈ List.range' (20*(i/20)) 20 := by
    rw [List.mem_range']
    exact ⟨i%20,by omega,by omega⟩
  have h1 := List.all_eq_true.mp (cert.2 (i/20) hj).2 i hm
  rw [he'] at h1
  have ha : cutBit b.2.1 i k = false := by
    cases h : cutBit b.2.1 i k
    · rfl
    · have hh := check_word_sound w b.2.1 i h0 k hk h
      rw [hp] at hh
      contradiction
  have hb : cutBit b.2.2 i k = false := by
    cases h : cutBit b.2.2 i k
    · rfl
    · have hh := link_word_sound w b.2.2 i h1 k hk h
      rw [hp] at hh
      contradiction
  have hc : cutBit (fuseBucket b).2 i k = false := by
    change cutBit (b.2.1 ||| b.2.2) i k = false
    unfold cutBit at ha hb ⊢
    simp only [Nat.testBit_or,ha,hb,Bool.or_self]
  unfold cutBucketRemaining
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_filterMap.mpr ⟨k,List.mem_range.mpr hk,by simp only [hc,Bool.false_eq_true,ite_false]; exact congrArg (fun v => some (v,4+6*k)) he'⟩

def linkRemaining (bs : List BothBucket) : List (List Int × Nat) :=
  bs.flatMap (cutBucketRemaining ∘ fuseBucket)

theorem combined_cover (bs : List BothBucket) (words : bs.flatMap Prod.fst = shortCandidates)
    (cert : ∀ b ∈ bs, linkBucketOK b)
    (w : List Int) (r : Nat) (red : Reduced w) (len : w.length ≤ 11)
    (range : r < 30) (h0 : first w r = true) (h1 : second w r = true) (h2 : third w r = true) :
    (w,r) ∈ linkRemaining bs := by
  have ⟨hw,hr⟩ := first_two_bounded_cover w red len r h0 h1
  rw [← words] at hw
  obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp hw
  let k := r/6
  have hk : k < 5 := by dsimp [k]; omega
  have eq : 4+6*k = r := by dsimp [k]; omega
  have h := both_in_bucket b (cert b hb) w hw k hk (eq.symm ▸ h2)
  exact List.mem_flatMap.mpr ⟨b,hb,eq ▸ h⟩

#print axioms combined_cover
end AK3.FactorLower.Shortlist
