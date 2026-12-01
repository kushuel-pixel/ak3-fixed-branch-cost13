import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix573 : List Int := [-1,6,1,1,1,-6]
private def w573_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,6,1,1,1,-6]
private theorem k573_0 : ClosedSkeleton12 w573_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w573_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w573_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w573_0 28 (by decide +kernel))
private def w573_1 : List Int := [6,6,6,-1,-1,-1,-1,6,1,1,1,-6]
private theorem k573_1 : ClosedSkeleton12 w573_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,6,1,1,1,-6]
private theorem k573_2 : ClosedSkeleton12 w573_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,6,1,1,1,-6]
private theorem k573_3 : ClosedSkeleton12 w573_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w573_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_3 28 (by decide +kernel))
private def w573_4 : List Int := [1,6,6,-1,6,-1,-1,6,1,1,1,-6]
private theorem k573_4 : ClosedSkeleton12 w573_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w573_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w573_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w573_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_4 28 (by decide +kernel))
private def w573_5 : List Int := [1,6,6,1,6,-1,-1,6,1,1,1,-6]
private theorem k573_5 : ClosedSkeleton12 w573_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_6 : List Int := [-1,-1,6,6,6,-1,-1,6,1,1,1,-6]
private theorem k573_6 : ClosedSkeleton12 w573_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_7 : List Int := [6,-1,-6,-1,-1,-6,-1,6,1,1,1,-6]
private theorem k573_7 : ClosedSkeleton12 w573_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w573_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_7 28 (by decide +kernel))
private def w573_8 : List Int := [6,-1,6,-1,-1,-6,-1,6,1,1,1,-6]
private theorem k573_8 : ClosedSkeleton12 w573_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_9 : List Int := [-6,-6,-1,-6,1,-6,-1,6,1,1,1,-6]
private theorem k573_9 : ClosedSkeleton12 w573_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_10 : List Int := [-6,-6,-1,6,1,-6,-1,6,1,1,1,-6]
private theorem k573_10 : ClosedSkeleton12 w573_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,6,1,1,1,-6]
private theorem k573_11 : ClosedSkeleton12 w573_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_12 : List Int := [-6,1,1,1,-6,-6,-1,6,1,1,1,-6]
private theorem k573_12 : ClosedSkeleton12 w573_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_13 : List Int := [1,1,-6,1,-6,-6,-1,6,1,1,1,-6]
private theorem k573_13 : ClosedSkeleton12 w573_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_14 : List Int := [6,-1,-1,-1,6,6,-1,6,1,1,1,-6]
private theorem k573_14 : ClosedSkeleton12 w573_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w573_15 : List Int := [6,1,1,1,6,6,-1,6,1,1,1,-6]
private theorem k573_15 : ClosedSkeleton12 w573_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w573_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w573_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w573_15 28 (by decide +kernel))
def bucket573 : List (List Int) := [w573_0,w573_1,w573_2,w573_3,w573_4,w573_5,w573_6,w573_7,w573_8,w573_9,w573_10,w573_11,w573_12,w573_13,w573_14,w573_15]
private theorem cov573 : dfaShardWords suffix573 6 = bucket573 := by decide +kernel
theorem close573 (v : List Int) (hv : v ∈ dfaShardWords suffix573 6) : ClosedSkeleton12 v := by
  rw [cov573] at hv
  simp only [bucket573,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k573_0
  · exact hv.symm ▸ k573_1
  · exact hv.symm ▸ k573_2
  · exact hv.symm ▸ k573_3
  · exact hv.symm ▸ k573_4
  · exact hv.symm ▸ k573_5
  · exact hv.symm ▸ k573_6
  · exact hv.symm ▸ k573_7
  · exact hv.symm ▸ k573_8
  · exact hv.symm ▸ k573_9
  · exact hv.symm ▸ k573_10
  · exact hv.symm ▸ k573_11
  · exact hv.symm ▸ k573_12
  · exact hv.symm ▸ k573_13
  · exact hv.symm ▸ k573_14
  · exact hv.symm ▸ k573_15
#print axioms close573
end AK3.Cost13.Batch
