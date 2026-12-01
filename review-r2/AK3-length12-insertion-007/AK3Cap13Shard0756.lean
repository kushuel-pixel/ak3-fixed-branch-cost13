import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix756 : List Int := [-1,-1,-1,-6,-1,6]
private def w756_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-1,-1,-6,-1,6]
private theorem k756_0 : ClosedSkeleton12 w756_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_1 : List Int := [6,6,6,-1,-1,-1,-1,-1,-1,-6,-1,6]
private theorem k756_1 : ClosedSkeleton12 w756_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-1,-1,-6,-1,6]
private theorem k756_2 : ClosedSkeleton12 w756_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_3 : ClosedSkeleton12 w756_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_3 28 (by decide +kernel))
private def w756_4 : List Int := [1,6,6,-1,6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_4 : ClosedSkeleton12 w756_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w756_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_4 28 (by decide +kernel))
private def w756_5 : List Int := [1,6,6,1,6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_5 : ClosedSkeleton12 w756_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_6 : List Int := [-1,-1,6,6,6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_6 : ClosedSkeleton12 w756_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_7 : ClosedSkeleton12 w756_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w756_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_7 28 (by decide +kernel))
private def w756_8 : List Int := [6,-1,6,-1,-1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_8 : ClosedSkeleton12 w756_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w756_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_8 28 (by decide +kernel))
private def w756_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_9 : ClosedSkeleton12 w756_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_10 : List Int := [-6,-6,-1,6,1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_10 : ClosedSkeleton12 w756_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-1,-1,-6,-1,6]
private theorem k756_11 : ClosedSkeleton12 w756_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_12 : List Int := [-6,1,1,1,-6,-6,-1,-1,-1,-6,-1,6]
private theorem k756_12 : ClosedSkeleton12 w756_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_12 28 (by decide +kernel))
private def w756_13 : List Int := [1,1,-6,1,-6,-6,-1,-1,-1,-6,-1,6]
private theorem k756_13 : ClosedSkeleton12 w756_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_13 28 (by decide +kernel))
private def w756_14 : List Int := [6,-1,-1,-1,6,6,-1,-1,-1,-6,-1,6]
private theorem k756_14 : ClosedSkeleton12 w756_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_15 : List Int := [6,1,1,1,6,6,-1,-1,-1,-6,-1,6]
private theorem k756_15 : ClosedSkeleton12 w756_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket756 : List (List Int) := [w756_0,w756_1,w756_2,w756_3,w756_4,w756_5,w756_6,w756_7,w756_8,w756_9,w756_10,w756_11,w756_12,w756_13,w756_14,w756_15]
private theorem cov756 : dfaShardWords suffix756 6 = bucket756 := by decide +kernel
theorem close756 (v : List Int) (hv : v ∈ dfaShardWords suffix756 6) : ClosedSkeleton12 v := by
  rw [cov756] at hv
  simp only [bucket756,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k756_0
  · exact hv.symm ▸ k756_1
  · exact hv.symm ▸ k756_2
  · exact hv.symm ▸ k756_3
  · exact hv.symm ▸ k756_4
  · exact hv.symm ▸ k756_5
  · exact hv.symm ▸ k756_6
  · exact hv.symm ▸ k756_7
  · exact hv.symm ▸ k756_8
  · exact hv.symm ▸ k756_9
  · exact hv.symm ▸ k756_10
  · exact hv.symm ▸ k756_11
  · exact hv.symm ▸ k756_12
  · exact hv.symm ▸ k756_13
  · exact hv.symm ▸ k756_14
  · exact hv.symm ▸ k756_15
#print axioms close756
end AK3.Cost13.Batch
