import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix67 : List Int := [1,-6,1,6,-1,-1]
private def w67_0 : List Int := [-6,-6,-6,1,1,1,1,-6,1,6,-1,-1]
private theorem k67_0 : ClosedSkeleton12 w67_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_1 : List Int := [6,6,6,1,1,1,1,-6,1,6,-1,-1]
private theorem k67_1 : ClosedSkeleton12 w67_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_2 : List Int := [1,-6,-1,6,1,1,1,-6,1,6,-1,-1]
private theorem k67_2 : ClosedSkeleton12 w67_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 28 (by decide +kernel))
private def w67_3 : List Int := [1,-6,1,6,1,1,1,-6,1,6,-1,-1]
private theorem k67_3 : ClosedSkeleton12 w67_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_4 : List Int := [-6,1,1,-6,-6,1,1,-6,1,6,-1,-1]
private theorem k67_4 : ClosedSkeleton12 w67_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_4 28 (by decide +kernel))
private def w67_5 : List Int := [1,1,-6,-6,-6,1,1,-6,1,6,-1,-1]
private theorem k67_5 : ClosedSkeleton12 w67_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_6 : List Int := [6,6,1,1,6,1,1,-6,1,6,-1,-1]
private theorem k67_6 : ClosedSkeleton12 w67_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_6 28 (by decide +kernel))
private def w67_7 : List Int := [1,1,6,6,6,1,1,-6,1,6,-1,-1]
private theorem k67_7 : ClosedSkeleton12 w67_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_7 28 (by decide +kernel))
private def w67_8 : List Int := [6,-1,-6,-1,-1,-6,1,-6,1,6,-1,-1]
private theorem k67_8 : ClosedSkeleton12 w67_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_8 28 (by decide +kernel))
private def w67_9 : List Int := [6,-1,6,-1,-1,-6,1,-6,1,6,-1,-1]
private theorem k67_9 : ClosedSkeleton12 w67_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_10 : List Int := [-6,-6,-1,-6,1,-6,1,-6,1,6,-1,-1]
private theorem k67_10 : ClosedSkeleton12 w67_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_11 : List Int := [-6,-6,-1,6,1,-6,1,-6,1,6,-1,-1]
private theorem k67_11 : ClosedSkeleton12 w67_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_12 : List Int := [-6,-1,-1,-1,-6,-6,1,-6,1,6,-1,-1]
private theorem k67_12 : ClosedSkeleton12 w67_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_13 : List Int := [-6,1,1,1,-6,-6,1,-6,1,6,-1,-1]
private theorem k67_13 : ClosedSkeleton12 w67_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_14 : List Int := [1,1,-6,1,-6,-6,1,-6,1,6,-1,-1]
private theorem k67_14 : ClosedSkeleton12 w67_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_15 : List Int := [6,-1,-1,-1,6,6,1,-6,1,6,-1,-1]
private theorem k67_15 : ClosedSkeleton12 w67_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_16 : List Int := [6,1,1,1,6,6,1,-6,1,6,-1,-1]
private theorem k67_16 : ClosedSkeleton12 w67_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_16 28 (by decide +kernel))
def bucket67 : List (List Int) := [w67_0,w67_1,w67_2,w67_3,w67_4,w67_5,w67_6,w67_7,w67_8,w67_9,w67_10,w67_11,w67_12,w67_13,w67_14,w67_15,w67_16]
private theorem cov67 : dfaShardWords suffix67 6 = bucket67 := by decide +kernel
theorem close67 (v : List Int) (hv : v ∈ dfaShardWords suffix67 6) : ClosedSkeleton12 v := by
  rw [cov67] at hv
  simp only [bucket67,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k67_0
  · exact hv.symm ▸ k67_1
  · exact hv.symm ▸ k67_2
  · exact hv.symm ▸ k67_3
  · exact hv.symm ▸ k67_4
  · exact hv.symm ▸ k67_5
  · exact hv.symm ▸ k67_6
  · exact hv.symm ▸ k67_7
  · exact hv.symm ▸ k67_8
  · exact hv.symm ▸ k67_9
  · exact hv.symm ▸ k67_10
  · exact hv.symm ▸ k67_11
  · exact hv.symm ▸ k67_12
  · exact hv.symm ▸ k67_13
  · exact hv.symm ▸ k67_14
  · exact hv.symm ▸ k67_15
  · exact hv.symm ▸ k67_16
#print axioms close67
end AK3.Cost13.Batch
