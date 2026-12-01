import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix407 : List Int := [6,-1,-1,-1,6,1]
private def w407_0 : List Int := [1,-6,-6,-1,-1,-1,6,-1,-1,-1,6,1]
private theorem k407_0 : ClosedSkeleton12 w407_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_1 : List Int := [-6,1,-6,1,-6,-1,6,-1,-1,-1,6,1]
private theorem k407_1 : ClosedSkeleton12 w407_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_2 : List Int := [-6,-6,1,-6,-6,-1,6,-1,-1,-1,6,1]
private theorem k407_2 : ClosedSkeleton12 w407_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_3 : List Int := [6,-1,-6,-1,6,-1,6,-1,-1,-1,6,1]
private theorem k407_3 : ClosedSkeleton12 w407_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_3 28 (by decide +kernel))
private def w407_4 : List Int := [6,-1,6,-1,6,-1,6,-1,-1,-1,6,1]
private theorem k407_4 : ClosedSkeleton12 w407_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_5 : List Int := [1,-6,-6,1,1,1,6,-1,-1,-1,6,1]
private theorem k407_5 : ClosedSkeleton12 w407_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_6 : List Int := [6,-1,-1,6,1,1,6,-1,-1,-1,6,1]
private theorem k407_6 : ClosedSkeleton12 w407_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_7 : List Int := [-6,1,-6,-1,-6,1,6,-1,-1,-1,6,1]
private theorem k407_7 : ClosedSkeleton12 w407_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_8 : List Int := [6,1,-6,1,-6,1,6,-1,-1,-1,6,1]
private theorem k407_8 : ClosedSkeleton12 w407_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_8 28 (by decide +kernel))
private def w407_9 : List Int := [-6,-1,-6,-1,6,1,6,-1,-1,-1,6,1]
private theorem k407_9 : ClosedSkeleton12 w407_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_10 : List Int := [-1,6,1,1,6,1,6,-1,-1,-1,6,1]
private theorem k407_10 : ClosedSkeleton12 w407_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_11 : List Int := [-6,-6,-6,-1,-1,6,6,-1,-1,-1,6,1]
private theorem k407_11 : ClosedSkeleton12 w407_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_12 : List Int := [6,6,6,-1,-1,6,6,-1,-1,-1,6,1]
private theorem k407_12 : ClosedSkeleton12 w407_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_13 : List Int := [-6,-1,-6,-6,-1,6,6,-1,-1,-1,6,1]
private theorem k407_13 : ClosedSkeleton12 w407_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_14 : List Int := [-1,-6,1,6,1,6,6,-1,-1,-1,6,1]
private theorem k407_14 : ClosedSkeleton12 w407_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w407_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 28 (by decide +kernel))
private def w407_15 : List Int := [1,6,6,-1,6,6,6,-1,-1,-1,6,1]
private theorem k407_15 : ClosedSkeleton12 w407_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_16 : List Int := [1,6,6,1,6,6,6,-1,-1,-1,6,1]
private theorem k407_16 : ClosedSkeleton12 w407_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_17 : List Int := [-1,-1,6,6,6,6,6,-1,-1,-1,6,1]
private theorem k407_17 : ClosedSkeleton12 w407_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket407 : List (List Int) := [w407_0,w407_1,w407_2,w407_3,w407_4,w407_5,w407_6,w407_7,w407_8,w407_9,w407_10,w407_11,w407_12,w407_13,w407_14,w407_15,w407_16,w407_17]
private theorem cov407 : dfaShardWords suffix407 6 = bucket407 := by decide +kernel
theorem close407 (v : List Int) (hv : v ∈ dfaShardWords suffix407 6) : ClosedSkeleton12 v := by
  rw [cov407] at hv
  simp only [bucket407,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k407_0
  · exact hv.symm ▸ k407_1
  · exact hv.symm ▸ k407_2
  · exact hv.symm ▸ k407_3
  · exact hv.symm ▸ k407_4
  · exact hv.symm ▸ k407_5
  · exact hv.symm ▸ k407_6
  · exact hv.symm ▸ k407_7
  · exact hv.symm ▸ k407_8
  · exact hv.symm ▸ k407_9
  · exact hv.symm ▸ k407_10
  · exact hv.symm ▸ k407_11
  · exact hv.symm ▸ k407_12
  · exact hv.symm ▸ k407_13
  · exact hv.symm ▸ k407_14
  · exact hv.symm ▸ k407_15
  · exact hv.symm ▸ k407_16
  · exact hv.symm ▸ k407_17
#print axioms close407
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix408 : List Int := [-1,-6,-1,-1,6,1]
private def w408_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-6,-1,-1,6,1]
private theorem k408_0 : ClosedSkeleton12 w408_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w408_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-6,-1,-1,6,1]
private theorem k408_1 : ClosedSkeleton12 w408_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w408_1 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w408_1 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_1 28 (by decide +kernel))
private def w408_2 : List Int := [1,6,6,6,-1,-1,-1,-6,-1,-1,6,1]
private theorem k408_2 : ClosedSkeleton12 w408_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w408_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w408_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w408_2 28 (by decide +kernel))
private def w408_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-6,-1,-1,6,1]
private theorem k408_3 : ClosedSkeleton12 w408_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w408_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_3 28 (by decide +kernel))
private def w408_4 : List Int := [6,1,1,1,-6,-1,-1,-6,-1,-1,6,1]
private theorem k408_4 : ClosedSkeleton12 w408_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w408_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-6,-1,-1,6,1]
private theorem k408_5 : ClosedSkeleton12 w408_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_5 28 (by decide +kernel))
private def w408_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-6,-1,-1,6,1]
private theorem k408_6 : ClosedSkeleton12 w408_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_6 28 (by decide +kernel))
private def w408_7 : List Int := [-6,1,1,1,6,-1,-1,-6,-1,-1,6,1]
private theorem k408_7 : ClosedSkeleton12 w408_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w408_8 : List Int := [1,1,-6,1,6,-1,-1,-6,-1,-1,6,1]
private theorem k408_8 : ClosedSkeleton12 w408_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w408_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_8 28 (by decide +kernel))
private def w408_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-6,-1,-1,6,1]
private theorem k408_9 : ClosedSkeleton12 w408_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket408 : List (List Int) := [w408_0,w408_1,w408_2,w408_3,w408_4,w408_5,w408_6,w408_7,w408_8,w408_9]
private theorem cov408 : dfaShardWords suffix408 6 = bucket408 := by decide +kernel
theorem close408 (v : List Int) (hv : v ∈ dfaShardWords suffix408 6) : ClosedSkeleton12 v := by
  rw [cov408] at hv
  simp only [bucket408,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k408_0
  · exact hv.symm ▸ k408_1
  · exact hv.symm ▸ k408_2
  · exact hv.symm ▸ k408_3
  · exact hv.symm ▸ k408_4
  · exact hv.symm ▸ k408_5
  · exact hv.symm ▸ k408_6
  · exact hv.symm ▸ k408_7
  · exact hv.symm ▸ k408_8
  · exact hv.symm ▸ k408_9
#print axioms close408
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix409 : List Int := [1,-6,-1,-1,6,1]
private def w409_0 : List Int := [1,-6,-6,-6,1,1,1,-6,-1,-1,6,1]
private theorem k409_0 : ClosedSkeleton12 w409_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_1 : List Int := [1,6,6,6,1,1,1,-6,-1,-1,6,1]
private theorem k409_1 : ClosedSkeleton12 w409_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_2 : List Int := [-6,-6,-1,-1,-1,-6,1,-6,-1,-1,6,1]
private theorem k409_2 : ClosedSkeleton12 w409_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w409_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_2 28 (by decide +kernel))
private def w409_3 : List Int := [-6,-6,1,1,1,-6,1,-6,-1,-1,6,1]
private theorem k409_3 : ClosedSkeleton12 w409_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 28 (by decide +kernel))
private def w409_4 : List Int := [6,1,1,-6,1,-6,1,-6,-1,-1,6,1]
private theorem k409_4 : ClosedSkeleton12 w409_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_5 : List Int := [6,1,1,6,1,-6,1,-6,-1,-1,6,1]
private theorem k409_5 : ClosedSkeleton12 w409_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_6 : List Int := [-1,-6,-1,-1,-6,-6,1,-6,-1,-1,6,1]
private theorem k409_6 : ClosedSkeleton12 w409_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w409_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 28 (by decide +kernel))
private def w409_7 : List Int := [-1,-1,-1,-6,-6,-6,1,-6,-1,-1,6,1]
private theorem k409_7 : ClosedSkeleton12 w409_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_8 : List Int := [1,1,1,-6,-6,-6,1,-6,-1,-1,6,1]
private theorem k409_8 : ClosedSkeleton12 w409_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_8 28 (by decide +kernel))
private def w409_9 : List Int := [6,6,-1,-1,-1,6,1,-6,-1,-1,6,1]
private theorem k409_9 : ClosedSkeleton12 w409_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_9 28 (by decide +kernel))
private def w409_10 : List Int := [-1,6,6,-1,-1,6,1,-6,-1,-1,6,1]
private theorem k409_10 : ClosedSkeleton12 w409_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_11 : List Int := [6,6,1,1,1,6,1,-6,-1,-1,6,1]
private theorem k409_11 : ClosedSkeleton12 w409_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_12 : List Int := [1,1,6,6,1,6,1,-6,-1,-1,6,1]
private theorem k409_12 : ClosedSkeleton12 w409_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_13 : List Int := [6,-1,-6,1,6,6,1,-6,-1,-1,6,1]
private theorem k409_13 : ClosedSkeleton12 w409_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_14 : List Int := [6,-1,6,1,6,6,1,-6,-1,-1,6,1]
private theorem k409_14 : ClosedSkeleton12 w409_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_15 : List Int := [-1,-1,-1,6,6,6,1,-6,-1,-1,6,1]
private theorem k409_15 : ClosedSkeleton12 w409_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_16 : List Int := [1,1,1,6,6,6,1,-6,-1,-1,6,1]
private theorem k409_16 : ClosedSkeleton12 w409_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket409 : List (List Int) := [w409_0,w409_1,w409_2,w409_3,w409_4,w409_5,w409_6,w409_7,w409_8,w409_9,w409_10,w409_11,w409_12,w409_13,w409_14,w409_15,w409_16]
private theorem cov409 : dfaShardWords suffix409 6 = bucket409 := by decide +kernel
theorem close409 (v : List Int) (hv : v ∈ dfaShardWords suffix409 6) : ClosedSkeleton12 v := by
  rw [cov409] at hv
  simp only [bucket409,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k409_0
  · exact hv.symm ▸ k409_1
  · exact hv.symm ▸ k409_2
  · exact hv.symm ▸ k409_3
  · exact hv.symm ▸ k409_4
  · exact hv.symm ▸ k409_5
  · exact hv.symm ▸ k409_6
  · exact hv.symm ▸ k409_7
  · exact hv.symm ▸ k409_8
  · exact hv.symm ▸ k409_9
  · exact hv.symm ▸ k409_10
  · exact hv.symm ▸ k409_11
  · exact hv.symm ▸ k409_12
  · exact hv.symm ▸ k409_13
  · exact hv.symm ▸ k409_14
  · exact hv.symm ▸ k409_15
  · exact hv.symm ▸ k409_16
#print axioms close409
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix410 : List Int := [-6,-6,-1,-1,6,1]
private def w410_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-6,-1,-1,6,1]
private theorem k410_0 : ClosedSkeleton12 w410_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_0 28 (by decide +kernel))
private def w410_1 : List Int := [-1,6,-1,6,-1,-1,-6,-6,-1,-1,6,1]
private theorem k410_1 : ClosedSkeleton12 w410_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-6,-1,-1,6,1]
private theorem k410_2 : ClosedSkeleton12 w410_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-6,-1,-1,6,1]
private theorem k410_3 : ClosedSkeleton12 w410_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_4 : List Int := [-1,-1,6,1,1,1,-6,-6,-1,-1,6,1]
private theorem k410_4 : ClosedSkeleton12 w410_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_5 : List Int := [6,1,-6,-6,1,1,-6,-6,-1,-1,6,1]
private theorem k410_5 : ClosedSkeleton12 w410_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_5 28 (by decide +kernel))
private def w410_6 : List Int := [-1,-6,-6,-1,6,1,-6,-6,-1,-1,6,1]
private theorem k410_6 : ClosedSkeleton12 w410_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-6,-1,-1,6,1]
private theorem k410_7 : ClosedSkeleton12 w410_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_7 28 (by decide +kernel))
private def w410_8 : List Int := [1,-6,1,1,1,-6,-6,-6,-1,-1,6,1]
private theorem k410_8 : ClosedSkeleton12 w410_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_8 28 (by decide +kernel))
private def w410_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-6,-1,-1,6,1]
private theorem k410_9 : ClosedSkeleton12 w410_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_10 : List Int := [6,6,6,1,-6,-6,-6,-6,-1,-1,6,1]
private theorem k410_10 : ClosedSkeleton12 w410_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket410 : List (List Int) := [w410_0,w410_1,w410_2,w410_3,w410_4,w410_5,w410_6,w410_7,w410_8,w410_9,w410_10]
private theorem cov410 : dfaShardWords suffix410 6 = bucket410 := by decide +kernel
theorem close410 (v : List Int) (hv : v ∈ dfaShardWords suffix410 6) : ClosedSkeleton12 v := by
  rw [cov410] at hv
  simp only [bucket410,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k410_0
  · exact hv.symm ▸ k410_1
  · exact hv.symm ▸ k410_2
  · exact hv.symm ▸ k410_3
  · exact hv.symm ▸ k410_4
  · exact hv.symm ▸ k410_5
  · exact hv.symm ▸ k410_6
  · exact hv.symm ▸ k410_7
  · exact hv.symm ▸ k410_8
  · exact hv.symm ▸ k410_9
  · exact hv.symm ▸ k410_10
#print axioms close410
end AK3.Cost13.Batch
