import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix563 : List Int := [6,1,6,6,-1,-6]
private def w563_0 : List Int := [-6,-1,6,-1,-1,-1,6,1,6,6,-1,-6]
private theorem k563_0 : ClosedSkeleton12 w563_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w563_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 28 (by decide +kernel))
private def w563_1 : List Int := [1,-6,-6,-6,-1,-1,6,1,6,6,-1,-6]
private theorem k563_1 : ClosedSkeleton12 w563_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_2 : List Int := [1,6,6,6,-1,-1,6,1,6,6,-1,-6]
private theorem k563_2 : ClosedSkeleton12 w563_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_3 : List Int := [6,-1,-1,-1,-6,-1,6,1,6,6,-1,-6]
private theorem k563_3 : ClosedSkeleton12 w563_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_4 : List Int := [6,1,1,1,-6,-1,6,1,6,6,-1,-6]
private theorem k563_4 : ClosedSkeleton12 w563_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_5 : List Int := [-1,-6,1,-6,-6,-1,6,1,6,6,-1,-6]
private theorem k563_5 : ClosedSkeleton12 w563_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_6 : List Int := [-6,-1,-1,-1,6,-1,6,1,6,6,-1,-6]
private theorem k563_6 : ClosedSkeleton12 w563_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_7 : List Int := [-6,1,1,1,6,-1,6,1,6,6,-1,-6]
private theorem k563_7 : ClosedSkeleton12 w563_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w563_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_7 28 (by decide +kernel))
private def w563_8 : List Int := [1,1,-6,1,6,-1,6,1,6,6,-1,-6]
private theorem k563_8 : ClosedSkeleton12 w563_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_8 28 (by decide +kernel))
private def w563_9 : List Int := [-6,-1,6,1,1,1,6,1,6,6,-1,-6]
private theorem k563_9 : ClosedSkeleton12 w563_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_10 : List Int := [1,-6,-1,-6,-6,1,6,1,6,6,-1,-6]
private theorem k563_10 : ClosedSkeleton12 w563_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_11 : List Int := [1,-6,1,-6,-6,1,6,1,6,6,-1,-6]
private theorem k563_11 : ClosedSkeleton12 w563_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w563_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 28 (by decide +kernel))
private def w563_12 : List Int := [-1,-1,-6,-1,6,1,6,1,6,6,-1,-6]
private theorem k563_12 : ClosedSkeleton12 w563_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_13 : List Int := [-1,-1,-6,1,6,1,6,1,6,6,-1,-6]
private theorem k563_13 : ClosedSkeleton12 w563_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_14 : List Int := [-6,-6,-6,-6,-1,6,6,1,6,6,-1,-6]
private theorem k563_14 : ClosedSkeleton12 w563_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket563 : List (List Int) := [w563_0,w563_1,w563_2,w563_3,w563_4,w563_5,w563_6,w563_7,w563_8,w563_9,w563_10,w563_11,w563_12,w563_13,w563_14]
private theorem cov563 : dfaShardWords suffix563 6 = bucket563 := by decide +kernel
theorem close563 (v : List Int) (hv : v ∈ dfaShardWords suffix563 6) : ClosedSkeleton12 v := by
  rw [cov563] at hv
  simp only [bucket563,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k563_0
  · exact hv.symm ▸ k563_1
  · exact hv.symm ▸ k563_2
  · exact hv.symm ▸ k563_3
  · exact hv.symm ▸ k563_4
  · exact hv.symm ▸ k563_5
  · exact hv.symm ▸ k563_6
  · exact hv.symm ▸ k563_7
  · exact hv.symm ▸ k563_8
  · exact hv.symm ▸ k563_9
  · exact hv.symm ▸ k563_10
  · exact hv.symm ▸ k563_11
  · exact hv.symm ▸ k563_12
  · exact hv.symm ▸ k563_13
  · exact hv.symm ▸ k563_14
#print axioms close563
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix564 : List Int := [-1,6,6,6,-1,-6]
private def w564_0 : List Int := [-1,6,1,-6,-1,-1,-1,6,6,6,-1,-6]
private theorem k564_0 : ClosedSkeleton12 w564_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_0 28 (by decide +kernel))
private def w564_1 : List Int := [-1,6,1,6,-1,-1,-1,6,6,6,-1,-6]
private theorem k564_1 : ClosedSkeleton12 w564_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_2 : List Int := [6,6,1,1,-6,-1,-1,6,6,6,-1,-6]
private theorem k564_2 : ClosedSkeleton12 w564_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_2 28 (by decide +kernel))
private def w564_3 : List Int := [-1,-1,-1,-1,6,-1,-1,6,6,6,-1,-6]
private theorem k564_3 : ClosedSkeleton12 w564_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_4 : List Int := [-6,1,1,6,6,-1,-1,6,6,6,-1,-6]
private theorem k564_4 : ClosedSkeleton12 w564_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w564_4 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 28 (by decide +kernel))
private def w564_5 : List Int := [6,1,6,-1,-1,-6,-1,6,6,6,-1,-6]
private theorem k564_5 : ClosedSkeleton12 w564_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_5 28 (by decide +kernel))
private def w564_6 : List Int := [-6,-6,1,6,1,-6,-1,6,6,6,-1,-6]
private theorem k564_6 : ClosedSkeleton12 w564_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_7 : List Int := [-1,6,-1,-6,-6,-6,-1,6,6,6,-1,-6]
private theorem k564_7 : ClosedSkeleton12 w564_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_8 : List Int := [6,1,-6,-1,-1,6,-1,6,6,6,-1,-6]
private theorem k564_8 : ClosedSkeleton12 w564_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 28 (by decide +kernel))
private def w564_9 : List Int := [6,6,1,-6,-1,6,-1,6,6,6,-1,-6]
private theorem k564_9 : ClosedSkeleton12 w564_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w564_9 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w564_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_9 28 (by decide +kernel))
private def w564_10 : List Int := [-6,1,-6,1,1,6,-1,6,6,6,-1,-6]
private theorem k564_10 : ClosedSkeleton12 w564_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_11 : List Int := [-6,-6,1,-6,1,6,-1,6,6,6,-1,-6]
private theorem k564_11 : ClosedSkeleton12 w564_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_11 28 (by decide +kernel))
private def w564_12 : List Int := [-1,-1,6,-1,6,6,-1,6,6,6,-1,-6]
private theorem k564_12 : ClosedSkeleton12 w564_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_13 : List Int := [-1,6,-1,6,6,6,-1,6,6,6,-1,-6]
private theorem k564_13 : ClosedSkeleton12 w564_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket564 : List (List Int) := [w564_0,w564_1,w564_2,w564_3,w564_4,w564_5,w564_6,w564_7,w564_8,w564_9,w564_10,w564_11,w564_12,w564_13]
private theorem cov564 : dfaShardWords suffix564 6 = bucket564 := by decide +kernel
theorem close564 (v : List Int) (hv : v ∈ dfaShardWords suffix564 6) : ClosedSkeleton12 v := by
  rw [cov564] at hv
  simp only [bucket564,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k564_0
  · exact hv.symm ▸ k564_1
  · exact hv.symm ▸ k564_2
  · exact hv.symm ▸ k564_3
  · exact hv.symm ▸ k564_4
  · exact hv.symm ▸ k564_5
  · exact hv.symm ▸ k564_6
  · exact hv.symm ▸ k564_7
  · exact hv.symm ▸ k564_8
  · exact hv.symm ▸ k564_9
  · exact hv.symm ▸ k564_10
  · exact hv.symm ▸ k564_11
  · exact hv.symm ▸ k564_12
  · exact hv.symm ▸ k564_13
#print axioms close564
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix565 : List Int := [1,6,6,6,-1,-6]
private def w565_0 : List Int := [1,1,6,1,1,1,1,6,6,6,-1,-6]
private theorem k565_0 : ClosedSkeleton12 w565_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_1 : List Int := [-1,6,1,-6,1,1,1,6,6,6,-1,-6]
private theorem k565_1 : ClosedSkeleton12 w565_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_2 : List Int := [-1,6,1,6,1,1,1,6,6,6,-1,-6]
private theorem k565_2 : ClosedSkeleton12 w565_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_3 : List Int := [1,-6,-6,-1,-6,1,1,6,6,6,-1,-6]
private theorem k565_3 : ClosedSkeleton12 w565_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_4 : List Int := [-1,-6,-1,-1,-1,-6,1,6,6,6,-1,-6]
private theorem k565_4 : ClosedSkeleton12 w565_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w565_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w565_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w565_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w565_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w565_4 28 (by decide +kernel))
private def w565_5 : List Int := [-1,-1,-1,-6,-1,-6,1,6,6,6,-1,-6]
private theorem k565_5 : ClosedSkeleton12 w565_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_6 : List Int := [1,1,1,-6,-1,-6,1,6,6,6,-1,-6]
private theorem k565_6 : ClosedSkeleton12 w565_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_7 : List Int := [-1,-6,1,1,1,-6,1,6,6,6,-1,-6]
private theorem k565_7 : ClosedSkeleton12 w565_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_8 : List Int := [-6,-6,-6,-1,-6,-6,1,6,6,6,-1,-6]
private theorem k565_8 : ClosedSkeleton12 w565_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_9 : List Int := [6,6,6,-1,-6,-6,1,6,6,6,-1,-6]
private theorem k565_9 : ClosedSkeleton12 w565_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_10 : List Int := [-6,-1,-6,-6,-6,-6,1,6,6,6,-1,-6]
private theorem k565_10 : ClosedSkeleton12 w565_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_11 : List Int := [1,-6,-6,-6,1,6,1,6,6,6,-1,-6]
private theorem k565_11 : ClosedSkeleton12 w565_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_12 : List Int := [1,6,6,6,1,6,1,6,6,6,-1,-6]
private theorem k565_12 : ClosedSkeleton12 w565_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket565 : List (List Int) := [w565_0,w565_1,w565_2,w565_3,w565_4,w565_5,w565_6,w565_7,w565_8,w565_9,w565_10,w565_11,w565_12]
private theorem cov565 : dfaShardWords suffix565 6 = bucket565 := by decide +kernel
theorem close565 (v : List Int) (hv : v ∈ dfaShardWords suffix565 6) : ClosedSkeleton12 v := by
  rw [cov565] at hv
  simp only [bucket565,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k565_0
  · exact hv.symm ▸ k565_1
  · exact hv.symm ▸ k565_2
  · exact hv.symm ▸ k565_3
  · exact hv.symm ▸ k565_4
  · exact hv.symm ▸ k565_5
  · exact hv.symm ▸ k565_6
  · exact hv.symm ▸ k565_7
  · exact hv.symm ▸ k565_8
  · exact hv.symm ▸ k565_9
  · exact hv.symm ▸ k565_10
  · exact hv.symm ▸ k565_11
  · exact hv.symm ▸ k565_12
#print axioms close565
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix566 : List Int := [6,6,6,6,-1,-6]
private def w566_0 : List Int := [-6,1,1,-6,-1,-1,6,6,6,6,-1,-6]
private theorem k566_0 : ClosedSkeleton12 w566_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_1 : List Int := [1,1,-6,-6,-1,-1,6,6,6,6,-1,-6]
private theorem k566_1 : ClosedSkeleton12 w566_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_2 : List Int := [1,6,1,1,-6,-1,6,6,6,6,-1,-6]
private theorem k566_2 : ClosedSkeleton12 w566_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_3 : List Int := [6,1,6,1,-6,-1,6,6,6,6,-1,-6]
private theorem k566_3 : ClosedSkeleton12 w566_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_4 : List Int := [-6,1,-6,-1,6,-1,6,6,6,6,-1,-6]
private theorem k566_4 : ClosedSkeleton12 w566_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_5 : List Int := [6,1,-6,1,6,-1,6,6,6,6,-1,-6]
private theorem k566_5 : ClosedSkeleton12 w566_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_6 : List Int := [6,6,-1,6,6,1,6,6,6,6,-1,-6]
private theorem k566_6 : ClosedSkeleton12 w566_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_7 : List Int := [-1,6,6,6,6,1,6,6,6,6,-1,-6]
private theorem k566_7 : ClosedSkeleton12 w566_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_8 : List Int := [1,1,6,-1,-1,6,6,6,6,6,-1,-6]
private theorem k566_8 : ClosedSkeleton12 w566_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_9 : List Int := [1,6,-1,-6,-1,6,6,6,6,6,-1,-6]
private theorem k566_9 : ClosedSkeleton12 w566_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w566_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w566_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w566_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w566_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w566_9 28 (by decide +kernel))
private def w566_10 : List Int := [-6,-1,6,6,1,6,6,6,6,6,-1,-6]
private theorem k566_10 : ClosedSkeleton12 w566_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w566_11 : List Int := [-1,-6,-6,1,6,6,6,6,6,6,-1,-6]
private theorem k566_11 : ClosedSkeleton12 w566_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket566 : List (List Int) := [w566_0,w566_1,w566_2,w566_3,w566_4,w566_5,w566_6,w566_7,w566_8,w566_9,w566_10,w566_11]
private theorem cov566 : dfaShardWords suffix566 6 = bucket566 := by decide +kernel
theorem close566 (v : List Int) (hv : v ∈ dfaShardWords suffix566 6) : ClosedSkeleton12 v := by
  rw [cov566] at hv
  simp only [bucket566,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k566_0
  · exact hv.symm ▸ k566_1
  · exact hv.symm ▸ k566_2
  · exact hv.symm ▸ k566_3
  · exact hv.symm ▸ k566_4
  · exact hv.symm ▸ k566_5
  · exact hv.symm ▸ k566_6
  · exact hv.symm ▸ k566_7
  · exact hv.symm ▸ k566_8
  · exact hv.symm ▸ k566_9
  · exact hv.symm ▸ k566_10
  · exact hv.symm ▸ k566_11
#print axioms close566
end AK3.Cost13.Batch
