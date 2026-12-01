import AK3FactorThirdCount
import AK3FactorThirdShard00_0
import AK3FactorThirdShard00_1
import AK3FactorThirdShard00_2
import AK3FactorThirdShard01_0
import AK3FactorThirdShard01_1
import AK3FactorThirdShard01_2
import AK3FactorThirdShard02_0
import AK3FactorThirdShard02_1
import AK3FactorThirdShard02_2
import AK3FactorThirdShard03_0
import AK3FactorThirdShard03_1
import AK3FactorThirdShard03_2
import AK3FactorThirdShard04_0
import AK3FactorThirdShard04_1
import AK3FactorThirdShard04_2
import AK3FactorThirdShard05_0
import AK3FactorThirdShard05_1
import AK3FactorThirdShard05_2
import AK3FactorThirdShard06_0
import AK3FactorThirdShard06_1
import AK3FactorThirdShard06_2
import AK3FactorThirdShard07_0
import AK3FactorThirdShard07_1
import AK3FactorThirdShard07_2
import AK3FactorThirdShard08_0
import AK3FactorThirdShard08_1
import AK3FactorThirdShard08_2
import AK3FactorThirdShard09_0
import AK3FactorThirdShard09_1
import AK3FactorThirdShard09_2
import AK3FactorThirdShard10_0
import AK3FactorThirdShard10_1
import AK3FactorThirdShard10_2
import AK3FactorThirdShard11_0
import AK3FactorThirdShard11_1
import AK3FactorThirdShard11_2
import AK3FactorThirdShard12_0
import AK3FactorThirdShard12_1
import AK3FactorThirdShard12_2
import AK3FactorThirdShard13_0
import AK3FactorThirdShard13_1
import AK3FactorThirdShard13_2
import AK3FactorThirdShard14_0
import AK3FactorThirdShard14_1
import AK3FactorThirdShard14_2
import AK3FactorThirdShard15_0
import AK3FactorThirdShard15_1
import AK3FactorThirdShard15_2
import AK3FactorThirdShard16_0
import AK3FactorThirdShard16_1
import AK3FactorThirdShard16_2
import AK3FactorThirdShard17_0
import AK3FactorThirdShard17_1
import AK3FactorThirdShard17_2
import AK3FactorThirdShard18_0
import AK3FactorThirdShard18_1
import AK3FactorThirdShard18_2
import AK3FactorThirdShard19_0
import AK3FactorThirdShard19_1
import AK3FactorThirdShard19_2
import AK3FactorThirdShard20_0
import AK3FactorThirdShard20_1
import AK3FactorThirdShard20_2
import AK3FactorThirdShard21_0
import AK3FactorThirdShard21_1
import AK3FactorThirdShard21_2
import AK3FactorThirdShard22_0
import AK3FactorThirdShard22_1
import AK3FactorThirdShard22_2
import AK3FactorThirdShard23_0
import AK3FactorThirdShard23_1
import AK3FactorThirdShard23_2
import AK3FactorThirdShard24_0
import AK3FactorThirdShard24_1
import AK3FactorThirdShard24_2
import AK3FactorThirdShard25_0
import AK3FactorThirdShard25_1
import AK3FactorThirdShard25_2
import AK3FactorThirdShard26_0
import AK3FactorThirdShard26_1
import AK3FactorThirdShard26_2
import AK3FactorThirdShard27_0
import AK3FactorThirdShard27_1
import AK3FactorThirdShard27_2
import AK3FactorThirdShard28_0
import AK3FactorThirdShard28_1
import AK3FactorThirdShard28_2
import AK3FactorThirdShard29_0
import AK3FactorThirdShard29_1
import AK3FactorThirdShard29_2
import AK3FactorThirdShard30_0
import AK3FactorThirdShard30_1
import AK3FactorThirdShard30_2
import AK3FactorThirdShard31_0
import AK3FactorThirdShard31_1
import AK3FactorThirdShard31_2
import AK3FactorThirdShard32_0
import AK3FactorThirdShard32_1
import AK3FactorThirdShard32_2
import AK3FactorThirdShard33_0
import AK3FactorThirdShard33_1
import AK3FactorThirdShard33_2
import AK3FactorThirdShard34_0
import AK3FactorThirdShard34_1
import AK3FactorThirdShard34_2
import AK3FactorThirdShard35_0
import AK3FactorThirdShard35_1
import AK3FactorThirdShard35_2

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000
theorem cut_words : (cutBuckets.flatMap Prod.fst) = shortCandidates := by
  simp only [cutBuckets,shortCandidates,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
theorem all_certified (b : CutBucket) (hb : b ∈ cutBuckets) :
    b.1.length ≤ 60 ∧ ∀ j < 3, checkSlice b.1 b.2 (20*j) 20 = true := by
  simp only [cutBuckets,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert00_0
    · exact cutCert00_1
    · exact cutCert00_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert01_0
    · exact cutCert01_1
    · exact cutCert01_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert02_0
    · exact cutCert02_1
    · exact cutCert02_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert03_0
    · exact cutCert03_1
    · exact cutCert03_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert04_0
    · exact cutCert04_1
    · exact cutCert04_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert05_0
    · exact cutCert05_1
    · exact cutCert05_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert06_0
    · exact cutCert06_1
    · exact cutCert06_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert07_0
    · exact cutCert07_1
    · exact cutCert07_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert08_0
    · exact cutCert08_1
    · exact cutCert08_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert09_0
    · exact cutCert09_1
    · exact cutCert09_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert10_0
    · exact cutCert10_1
    · exact cutCert10_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert11_0
    · exact cutCert11_1
    · exact cutCert11_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert12_0
    · exact cutCert12_1
    · exact cutCert12_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert13_0
    · exact cutCert13_1
    · exact cutCert13_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert14_0
    · exact cutCert14_1
    · exact cutCert14_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert15_0
    · exact cutCert15_1
    · exact cutCert15_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert16_0
    · exact cutCert16_1
    · exact cutCert16_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert17_0
    · exact cutCert17_1
    · exact cutCert17_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert18_0
    · exact cutCert18_1
    · exact cutCert18_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert19_0
    · exact cutCert19_1
    · exact cutCert19_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert20_0
    · exact cutCert20_1
    · exact cutCert20_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert21_0
    · exact cutCert21_1
    · exact cutCert21_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert22_0
    · exact cutCert22_1
    · exact cutCert22_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert23_0
    · exact cutCert23_1
    · exact cutCert23_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert24_0
    · exact cutCert24_1
    · exact cutCert24_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert25_0
    · exact cutCert25_1
    · exact cutCert25_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert26_0
    · exact cutCert26_1
    · exact cutCert26_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert27_0
    · exact cutCert27_1
    · exact cutCert27_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert28_0
    · exact cutCert28_1
    · exact cutCert28_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert29_0
    · exact cutCert29_1
    · exact cutCert29_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert30_0
    · exact cutCert30_1
    · exact cutCert30_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert31_0
    · exact cutCert31_1
    · exact cutCert31_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert32_0
    · exact cutCert32_1
    · exact cutCert32_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert33_0
    · exact cutCert33_1
    · exact cutCert33_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert34_0
    · exact cutCert34_1
    · exact cutCert34_2
  · subst b
    refine ⟨by decide +kernel,?_⟩
    intro k hk
    interval_cases k
    · exact cutCert35_0
    · exact cutCert35_1
    · exact cutCert35_2

theorem third_pass_cover (w : List Int) (r : Nat) (red : Reduced w) (len : w.length ≤ 11)
    (range : r < 30) (h0 : first w r = true) (h1 : second w r = true) (h2 : third w r = true) :
    (w,r) ∈ cutRemaining cutBuckets :=
  full_cover cutBuckets cut_words all_certified w r red len range h0 h1 h2

#print axioms third_pass_cover
end AK3.FactorLower.Shortlist

