import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix467 : List Int := [6,6,-1,6,6,1]
private def w467_0 : List Int := [6,1,-6,-1,-1,-1,6,6,-1,6,6,1]
private theorem k467_0 : ClosedSkeleton12 w467_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_1 : List Int := [6,6,1,-6,-1,-1,6,6,-1,6,6,1]
private theorem k467_1 : ClosedSkeleton12 w467_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_2 : List Int := [1,1,6,-1,-6,-1,6,6,-1,6,6,1]
private theorem k467_2 : ClosedSkeleton12 w467_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_3 : List Int := [1,6,-1,-6,-6,-1,6,6,-1,6,6,1]
private theorem k467_3 : ClosedSkeleton12 w467_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_4 : List Int := [-1,-1,6,-1,6,-1,6,6,-1,6,6,1]
private theorem k467_4 : ClosedSkeleton12 w467_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_5 : List Int := [-1,6,-1,6,6,-1,6,6,-1,6,6,1]
private theorem k467_5 : ClosedSkeleton12 w467_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_6 : List Int := [6,1,-6,1,1,1,6,6,-1,6,6,1]
private theorem k467_6 : ClosedSkeleton12 w467_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_6 28 (by decide +kernel))
private def w467_7 : List Int := [1,1,-6,-1,-6,1,6,6,-1,6,6,1]
private theorem k467_7 : ClosedSkeleton12 w467_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w467_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_7 28 (by decide +kernel))
private def w467_8 : List Int := [-1,-6,-1,6,6,1,6,6,-1,6,6,1]
private theorem k467_8 : ClosedSkeleton12 w467_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_9 : List Int := [1,-6,-6,-1,-1,6,6,6,-1,6,6,1]
private theorem k467_9 : ClosedSkeleton12 w467_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_10 : List Int := [-1,-1,-6,-6,1,6,6,6,-1,6,6,1]
private theorem k467_10 : ClosedSkeleton12 w467_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w467_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_10 28 (by decide +kernel))
private def w467_11 : List Int := [6,-1,-6,-1,6,6,6,6,-1,6,6,1]
private theorem k467_11 : ClosedSkeleton12 w467_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w467_11 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 28 (by decide +kernel))
private def w467_12 : List Int := [6,-1,6,-1,6,6,6,6,-1,6,6,1]
private theorem k467_12 : ClosedSkeleton12 w467_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket467 : List (List Int) := [w467_0,w467_1,w467_2,w467_3,w467_4,w467_5,w467_6,w467_7,w467_8,w467_9,w467_10,w467_11,w467_12]
private theorem cov467 : dfaShardWords suffix467 6 = bucket467 := by decide +kernel
theorem close467 (v : List Int) (hv : v ∈ dfaShardWords suffix467 6) : ClosedSkeleton12 v := by
  rw [cov467] at hv
  simp only [bucket467,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k467_0
  · exact hv.symm ▸ k467_1
  · exact hv.symm ▸ k467_2
  · exact hv.symm ▸ k467_3
  · exact hv.symm ▸ k467_4
  · exact hv.symm ▸ k467_5
  · exact hv.symm ▸ k467_6
  · exact hv.symm ▸ k467_7
  · exact hv.symm ▸ k467_8
  · exact hv.symm ▸ k467_9
  · exact hv.symm ▸ k467_10
  · exact hv.symm ▸ k467_11
  · exact hv.symm ▸ k467_12
#print axioms close467
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix468 : List Int := [1,1,1,6,6,1]
private def w468_0 : List Int := [-6,-6,1,6,1,1,1,1,1,6,6,1]
private theorem k468_0 : ClosedSkeleton12 w468_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_1 : List Int := [-1,6,-1,-6,-6,1,1,1,1,6,6,1]
private theorem k468_1 : ClosedSkeleton12 w468_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_2 : List Int := [1,1,6,-1,6,1,1,1,1,6,6,1]
private theorem k468_2 : ClosedSkeleton12 w468_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_3 : List Int := [1,6,6,-1,-1,-6,1,1,1,6,6,1]
private theorem k468_3 : ClosedSkeleton12 w468_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_4 : List Int := [-1,-1,6,6,-1,-6,1,1,1,6,6,1]
private theorem k468_4 : ClosedSkeleton12 w468_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_5 : List Int := [1,6,6,1,1,-6,1,1,1,6,6,1]
private theorem k468_5 : ClosedSkeleton12 w468_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_6 : List Int := [-1,-1,6,6,1,-6,1,1,1,6,6,1]
private theorem k468_6 : ClosedSkeleton12 w468_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_7 : List Int := [-6,-1,6,-1,-6,-6,1,1,1,6,6,1]
private theorem k468_7 : ClosedSkeleton12 w468_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w468_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 28 (by decide +kernel))
private def w468_8 : List Int := [1,-6,-6,-6,-6,-6,1,1,1,6,6,1]
private theorem k468_8 : ClosedSkeleton12 w468_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_9 : List Int := [-1,-1,-1,-1,-1,6,1,1,1,6,6,1]
private theorem k468_9 : ClosedSkeleton12 w468_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_10 : List Int := [-6,1,1,6,-1,6,1,1,1,6,6,1]
private theorem k468_10 : ClosedSkeleton12 w468_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_11 : List Int := [1,-6,-1,-1,6,6,1,1,1,6,6,1]
private theorem k468_11 : ClosedSkeleton12 w468_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w468_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w468_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w468_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_11 28 (by decide +kernel))
private def w468_12 : List Int := [1,-6,1,1,6,6,1,1,1,6,6,1]
private theorem k468_12 : ClosedSkeleton12 w468_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket468 : List (List Int) := [w468_0,w468_1,w468_2,w468_3,w468_4,w468_5,w468_6,w468_7,w468_8,w468_9,w468_10,w468_11,w468_12]
private theorem cov468 : dfaShardWords suffix468 6 = bucket468 := by decide +kernel
theorem close468 (v : List Int) (hv : v ∈ dfaShardWords suffix468 6) : ClosedSkeleton12 v := by
  rw [cov468] at hv
  simp only [bucket468,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k468_0
  · exact hv.symm ▸ k468_1
  · exact hv.symm ▸ k468_2
  · exact hv.symm ▸ k468_3
  · exact hv.symm ▸ k468_4
  · exact hv.symm ▸ k468_5
  · exact hv.symm ▸ k468_6
  · exact hv.symm ▸ k468_7
  · exact hv.symm ▸ k468_8
  · exact hv.symm ▸ k468_9
  · exact hv.symm ▸ k468_10
  · exact hv.symm ▸ k468_11
  · exact hv.symm ▸ k468_12
#print axioms close468
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix469 : List Int := [-6,1,1,6,6,1]
private def w469_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,1,1,6,6,1]
private theorem k469_0 : ClosedSkeleton12 w469_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_1 : List Int := [-6,1,6,6,-1,-1,-6,1,1,6,6,1]
private theorem k469_1 : ClosedSkeleton12 w469_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,1,1,6,6,1]
private theorem k469_2 : ClosedSkeleton12 w469_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_2 28 (by decide +kernel))
private def w469_3 : List Int := [1,-6,-6,-1,6,-1,-6,1,1,6,6,1]
private theorem k469_3 : ClosedSkeleton12 w469_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_3 28 (by decide +kernel))
private def w469_4 : List Int := [-1,6,-1,-6,1,1,-6,1,1,6,6,1]
private theorem k469_4 : ClosedSkeleton12 w469_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_4 28 (by decide +kernel))
private def w469_5 : List Int := [1,6,-1,6,1,1,-6,1,1,6,6,1]
private theorem k469_5 : ClosedSkeleton12 w469_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_5 28 (by decide +kernel))
private def w469_6 : List Int := [6,6,-1,-1,-6,1,-6,1,1,6,6,1]
private theorem k469_6 : ClosedSkeleton12 w469_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_7 : List Int := [-1,6,6,-1,-6,1,-6,1,1,6,6,1]
private theorem k469_7 : ClosedSkeleton12 w469_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_8 : List Int := [-6,-1,-1,6,6,1,-6,1,1,6,6,1]
private theorem k469_8 : ClosedSkeleton12 w469_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,1,1,6,6,1]
private theorem k469_9 : ClosedSkeleton12 w469_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_10 : List Int := [-6,-6,-1,6,-1,-6,-6,1,1,6,6,1]
private theorem k469_10 : ClosedSkeleton12 w469_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_10 28 (by decide +kernel))
private def w469_11 : List Int := [6,-1,-6,1,1,-6,-6,1,1,6,6,1]
private theorem k469_11 : ClosedSkeleton12 w469_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w469_11 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w469_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_11 28 (by decide +kernel))
private def w469_12 : List Int := [6,-1,6,1,1,-6,-6,1,1,6,6,1]
private theorem k469_12 : ClosedSkeleton12 w469_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 28 (by decide +kernel))
private def w469_13 : List Int := [-1,-1,-1,6,1,-6,-6,1,1,6,6,1]
private theorem k469_13 : ClosedSkeleton12 w469_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_14 : List Int := [1,1,1,6,1,-6,-6,1,1,6,6,1]
private theorem k469_14 : ClosedSkeleton12 w469_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_15 : List Int := [-1,-1,6,1,-6,-6,-6,1,1,6,6,1]
private theorem k469_15 : ClosedSkeleton12 w469_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_16 : List Int := [6,1,-6,-6,-6,-6,-6,1,1,6,6,1]
private theorem k469_16 : ClosedSkeleton12 w469_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_16 28 (by decide +kernel))
def bucket469 : List (List Int) := [w469_0,w469_1,w469_2,w469_3,w469_4,w469_5,w469_6,w469_7,w469_8,w469_9,w469_10,w469_11,w469_12,w469_13,w469_14,w469_15,w469_16]
private theorem cov469 : dfaShardWords suffix469 6 = bucket469 := by decide +kernel
theorem close469 (v : List Int) (hv : v ∈ dfaShardWords suffix469 6) : ClosedSkeleton12 v := by
  rw [cov469] at hv
  simp only [bucket469,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k469_0
  · exact hv.symm ▸ k469_1
  · exact hv.symm ▸ k469_2
  · exact hv.symm ▸ k469_3
  · exact hv.symm ▸ k469_4
  · exact hv.symm ▸ k469_5
  · exact hv.symm ▸ k469_6
  · exact hv.symm ▸ k469_7
  · exact hv.symm ▸ k469_8
  · exact hv.symm ▸ k469_9
  · exact hv.symm ▸ k469_10
  · exact hv.symm ▸ k469_11
  · exact hv.symm ▸ k469_12
  · exact hv.symm ▸ k469_13
  · exact hv.symm ▸ k469_14
  · exact hv.symm ▸ k469_15
  · exact hv.symm ▸ k469_16
#print axioms close469
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix470 : List Int := [6,1,1,6,6,1]
private def w470_0 : List Int := [6,-1,-1,-1,-1,-1,6,1,1,6,6,1]
private theorem k470_0 : ClosedSkeleton12 w470_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_1 : List Int := [-1,-6,1,-6,-1,-1,6,1,1,6,6,1]
private theorem k470_1 : ClosedSkeleton12 w470_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_2 : List Int := [-6,-6,1,1,-6,-1,6,1,1,6,6,1]
private theorem k470_2 : ClosedSkeleton12 w470_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_3 : List Int := [6,1,1,-6,-6,-1,6,1,1,6,6,1]
private theorem k470_3 : ClosedSkeleton12 w470_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_4 : List Int := [-6,-6,1,1,6,-1,6,1,1,6,6,1]
private theorem k470_4 : ClosedSkeleton12 w470_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_5 : List Int := [6,1,1,6,6,-1,6,1,1,6,6,1]
private theorem k470_5 : ClosedSkeleton12 w470_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_6 : List Int := [6,-1,-6,-6,1,1,6,1,1,6,6,1]
private theorem k470_6 : ClosedSkeleton12 w470_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_7 : List Int := [6,-1,6,6,1,1,6,1,1,6,6,1]
private theorem k470_7 : ClosedSkeleton12 w470_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_8 : List Int := [-1,6,6,1,-6,1,6,1,1,6,6,1]
private theorem k470_8 : ClosedSkeleton12 w470_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_9 : List Int := [-6,-6,-6,-6,-6,1,6,1,1,6,6,1]
private theorem k470_9 : ClosedSkeleton12 w470_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w470_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 28 (by decide +kernel))
private def w470_10 : List Int := [-6,1,-6,-1,-1,6,6,1,1,6,6,1]
private theorem k470_10 : ClosedSkeleton12 w470_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_11 : List Int := [6,6,1,-6,1,6,6,1,1,6,6,1]
private theorem k470_11 : ClosedSkeleton12 w470_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_12 : List Int := [-1,-1,6,1,6,6,6,1,1,6,6,1]
private theorem k470_12 : ClosedSkeleton12 w470_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket470 : List (List Int) := [w470_0,w470_1,w470_2,w470_3,w470_4,w470_5,w470_6,w470_7,w470_8,w470_9,w470_10,w470_11,w470_12]
private theorem cov470 : dfaShardWords suffix470 6 = bucket470 := by decide +kernel
theorem close470 (v : List Int) (hv : v ∈ dfaShardWords suffix470 6) : ClosedSkeleton12 v := by
  rw [cov470] at hv
  simp only [bucket470,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k470_0
  · exact hv.symm ▸ k470_1
  · exact hv.symm ▸ k470_2
  · exact hv.symm ▸ k470_3
  · exact hv.symm ▸ k470_4
  · exact hv.symm ▸ k470_5
  · exact hv.symm ▸ k470_6
  · exact hv.symm ▸ k470_7
  · exact hv.symm ▸ k470_8
  · exact hv.symm ▸ k470_9
  · exact hv.symm ▸ k470_10
  · exact hv.symm ▸ k470_11
  · exact hv.symm ▸ k470_12
#print axioms close470
end AK3.Cost13.Batch
