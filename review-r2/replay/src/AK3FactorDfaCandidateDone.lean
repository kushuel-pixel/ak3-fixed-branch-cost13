import AK3FactorDfaCandidateShard00
import AK3FactorDfaCandidateShard01
import AK3FactorDfaCandidateShard02
import AK3FactorDfaCandidateShard03
import AK3FactorDfaCandidateShard04
import AK3FactorDfaCandidateShard05
import AK3FactorDfaCandidateShard06
import AK3FactorDfaCandidateShard07
import AK3FactorDfaCandidateShard08
import AK3FactorDfaCandidateShard09
import AK3FactorDfaCandidateShard10
import AK3FactorDfaCandidateShard11
import AK3FactorDfaCandidateShard12
import AK3FactorDfaCandidateShard13
import AK3FactorDfaCandidateShard14
import AK3FactorDfaCandidateShard15
import AK3FactorDfaCandidateShard16
import AK3FactorDfaCandidateShard17
import AK3FactorDfaCandidateShard18
import AK3FactorDfaCandidateShard19
import AK3FactorDfaCandidateShard20
import AK3FactorDfaCandidateShard21
import AK3FactorDfaCandidateShard22
import AK3FactorDfaCandidateShard23
import AK3FactorDfaCandidateShard24
import AK3FactorDfaCandidateShard25
import AK3FactorDfaCandidateShard26
import AK3FactorDfaCandidateShard27
import AK3FactorDfaCandidateShard28
import AK3FactorDfaCandidateShard29
import AK3FactorDfaCandidateShard30
import AK3FactorDfaCandidateShard31
import AK3FactorDfaCandidateShard32
import AK3FactorDfaCandidateShard33
import AK3FactorDfaCandidateShard34
import AK3FactorDfaCandidateShard35

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
def shortCandidates := cand00 ++ cand01 ++ cand02 ++ cand03 ++ cand04 ++ cand05 ++ cand06 ++ cand07 ++ cand08 ++ cand09 ++ cand10 ++ cand11 ++ cand12 ++ cand13 ++ cand14 ++ cand15 ++ cand16 ++ cand17 ++ cand18 ++ cand19 ++ cand20 ++ cand21 ++ cand22 ++ cand23 ++ cand24 ++ cand25 ++ cand26 ++ cand27 ++ cand28 ++ cand29 ++ cand30 ++ cand31 ++ cand32 ++ cand33 ++ cand34 ++ cand35

theorem shortCandidates_count : shortCandidates.length = 1515 := by decide +kernel

theorem small_candidates_empty : collectAt [] 2 = [] := by decide +kernel

def bases3 : List (List Int) := [[-1, -1, -1], [-6, -1, -1], [6, -1, -1], [-1, -6, -1], [1, -6, -1], [-6, -6, -1], [-1, 6, -1], [1, 6, -1], [6, 6, -1], [1, 1, 1], [-6, 1, 1], [6, 1, 1], [-1, -6, 1], [1, -6, 1], [-6, -6, 1], [-1, 6, 1], [1, 6, 1], [6, 6, 1], [-1, -1, -6], [-6, -1, -6], [6, -1, -6], [1, 1, -6], [-6, 1, -6], [6, 1, -6], [-1, -6, -6], [1, -6, -6], [-6, -6, -6], [-1, -1, 6], [-6, -1, 6], [6, -1, 6], [1, 1, 6], [-6, 1, 6], [6, 1, 6], [-1, 6, 6], [1, 6, 6], [6, 6, 6]]

theorem base_table : leaves [] 3 = bases3 := by decide +kernel

theorem shard_subset (b : List Int) (hb : b ∈ bases3) (w : List Int)
    (hh : w ∈ collectAt b 7) : w ∈ shortCandidates := by
  simp only [bases3,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
  · subst b
    rw [candidateShard00] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hh)))))))))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard01] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard02] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard03] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard04] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard05] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard06] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard07] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))))))))
  · subst b
    rw [candidateShard08] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))))))))
  · subst b
    rw [candidateShard09] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))))))
  · subst b
    rw [candidateShard10] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))))))
  · subst b
    rw [candidateShard11] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))))
  · subst b
    rw [candidateShard12] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))))
  · subst b
    rw [candidateShard13] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))))
  · subst b
    rw [candidateShard14] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))))
  · subst b
    rw [candidateShard15] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))))
  · subst b
    rw [candidateShard16] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))))
  · subst b
    rw [candidateShard17] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))))
  · subst b
    rw [candidateShard18] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))))
  · subst b
    rw [candidateShard19] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))))
  · subst b
    rw [candidateShard20] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))))
  · subst b
    rw [candidateShard21] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))))
  · subst b
    rw [candidateShard22] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))))
  · subst b
    rw [candidateShard23] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))))
  · subst b
    rw [candidateShard24] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))))
  · subst b
    rw [candidateShard25] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))))
  · subst b
    rw [candidateShard26] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))))
  · subst b
    rw [candidateShard27] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))))
  · subst b
    rw [candidateShard28] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))
  · subst b
    rw [candidateShard29] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))
  · subst b
    rw [candidateShard30] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))
  · subst b
    rw [candidateShard31] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))
  · subst b
    rw [candidateShard32] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hh)))
  · subst b
    rw [candidateShard33] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inl (Or.inr hh))
  · subst b
    rw [candidateShard34] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inl (Or.inr hh)
  · subst b
    rw [candidateShard35] at hh
    simp only [shortCandidates,List.mem_append]
    exact Or.inr hh

theorem accepted_bounded_mem (w : List Int) (red : Reduced w) (len : w.length ≤ 10)
    (h : acceptedAt (runMachine M0 w) (runMachine M1 w) = true) :
    w ∈ shortCandidates := by
  rcases mem_shard_or_small w red len h with hs | ⟨b,hb,hw⟩
  · simp [small_candidates_empty] at hs
  · exact shard_subset b (base_table ▸ hb) w hw

#print axioms accepted_bounded_mem
end AK3.FactorLower.Shortlist

