import AK3FactorThirdLinkDone
import AK3FactorShortlistStatement
import AK3FactorLowerSound
import AK3FactorThirdFinishShard00
import AK3FactorThirdFinishShard01
import AK3FactorThirdFinishShard02
import AK3FactorThirdFinishShard03
import AK3FactorThirdFinishShard04
import AK3FactorThirdFinishShard05
import AK3FactorThirdFinishShard06
import AK3FactorThirdFinishShard07
import AK3FactorThirdFinishShard08
import AK3FactorThirdFinishShard09
import AK3FactorThirdFinishShard10
import AK3FactorThirdFinishShard11
import AK3FactorThirdFinishShard12
import AK3FactorThirdFinishShard13
import AK3FactorThirdFinishShard14
import AK3FactorThirdFinishShard15
import AK3FactorThirdFinishShard16
import AK3FactorThirdFinishShard17
import AK3FactorThirdFinishShard18
import AK3FactorThirdFinishShard19
import AK3FactorThirdFinishShard20
import AK3FactorThirdFinishShard21
import AK3FactorThirdFinishShard22
import AK3FactorThirdFinishShard23
import AK3FactorThirdFinishShard24
import AK3FactorThirdFinishShard25
import AK3FactorThirdFinishShard26
import AK3FactorThirdFinishShard27
import AK3FactorThirdFinishShard28
import AK3FactorThirdFinishShard29
import AK3FactorThirdFinishShard30
import AK3FactorThirdFinishShard31
import AK3FactorThirdFinishShard32
import AK3FactorThirdFinishShard33
import AK3FactorThirdFinishShard34
import AK3FactorThirdFinishShard35

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 500000
theorem every_bucket_tail (b : BothBucket) (hb : b ∈ linkBuckets)
    (z : List Int × Nat) (hw : z ∈ cutBucketRemaining (fuseBucket b))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  simp only [linkBuckets,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
  · subst b
    exact ends00 z hw ht
  · subst b
    exact ends01 z hw ht
  · subst b
    exact ends02 z hw ht
  · subst b
    exact ends03 z hw ht
  · subst b
    exact ends04 z hw ht
  · subst b
    exact ends05 z hw ht
  · subst b
    exact ends06 z hw ht
  · subst b
    exact ends07 z hw ht
  · subst b
    exact ends08 z hw ht
  · subst b
    exact ends09 z hw ht
  · subst b
    exact ends10 z hw ht
  · subst b
    exact ends11 z hw ht
  · subst b
    exact ends12 z hw ht
  · subst b
    exact ends13 z hw ht
  · subst b
    exact ends14 z hw ht
  · subst b
    exact ends15 z hw ht
  · subst b
    exact ends16 z hw ht
  · subst b
    exact ends17 z hw ht
  · subst b
    exact ends18 z hw ht
  · subst b
    exact ends19 z hw ht
  · subst b
    exact ends20 z hw ht
  · subst b
    exact ends21 z hw ht
  · subst b
    exact ends22 z hw ht
  · subst b
    exact ends23 z hw ht
  · subst b
    exact ends24 z hw ht
  · subst b
    exact ends25 z hw ht
  · subst b
    exact ends26 z hw ht
  · subst b
    exact ends27 z hw ht
  · subst b
    exact ends28 z hw ht
  · subst b
    exact ends29 z hw ht
  · subst b
    exact ends30 z hw ht
  · subst b
    exact ends31 z hw ht
  · subst b
    exact ends32 z hw ht
  · subst b
    exact ends33 z hw ht
  · subst b
    exact ends34 z hw ht
  · subst b
    exact ends35 z hw ht


theorem linked_tail_only (z : List Int × Nat) (hz : z ∈ linkRemaining linkBuckets)
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  have hz' : z ∈ linkBuckets.flatMap (cutBucketRemaining ∘ fuseBucket) := hz
  obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp hz'
  exact every_bucket_tail b hb z hw ht

#print axioms linked_tail_only
end AK3.FactorLower.Shortlist
