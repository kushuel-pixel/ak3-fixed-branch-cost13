import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix529 : List Int := [1,6,1,-6,-1,-6]
private def w529_0 : List Int := [-1,-6,-6,-6,1,1,1,6,1,-6,-1,-6]
private theorem k529_0 : ClosedSkeleton12 w529_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_1 : List Int := [6,6,-1,6,1,1,1,6,1,-6,-1,-6]
private theorem k529_1 : ClosedSkeleton12 w529_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 28 (by decide +kernel))
private def w529_2 : List Int := [-1,6,6,6,1,1,1,6,1,-6,-1,-6]
private theorem k529_2 : ClosedSkeleton12 w529_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w529_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 28 (by decide +kernel))
private def w529_3 : List Int := [6,-1,-1,-1,-6,1,1,6,1,-6,-1,-6]
private theorem k529_3 : ClosedSkeleton12 w529_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_4 : List Int := [6,1,1,1,-6,1,1,6,1,-6,-1,-6]
private theorem k529_4 : ClosedSkeleton12 w529_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_5 : List Int := [-1,-6,1,-6,-6,1,1,6,1,-6,-1,-6]
private theorem k529_5 : ClosedSkeleton12 w529_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w529_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_5 28 (by decide +kernel))
private def w529_6 : List Int := [-6,-1,-1,-1,6,1,1,6,1,-6,-1,-6]
private theorem k529_6 : ClosedSkeleton12 w529_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_7 : List Int := [-6,1,1,1,6,1,1,6,1,-6,-1,-6]
private theorem k529_7 : ClosedSkeleton12 w529_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_8 : List Int := [1,1,-6,1,6,1,1,6,1,-6,-1,-6]
private theorem k529_8 : ClosedSkeleton12 w529_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_9 : List Int := [6,-1,-1,6,-1,-6,1,6,1,-6,-1,-6]
private theorem k529_9 : ClosedSkeleton12 w529_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_10 : List Int := [1,-6,-1,-1,-6,-6,1,6,1,-6,-1,-6]
private theorem k529_10 : ClosedSkeleton12 w529_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_11 : List Int := [1,-6,1,1,-6,-6,1,6,1,-6,-1,-6]
private theorem k529_11 : ClosedSkeleton12 w529_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_12 : List Int := [1,6,6,-1,-1,6,1,6,1,-6,-1,-6]
private theorem k529_12 : ClosedSkeleton12 w529_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_12 28 (by decide +kernel))
private def w529_13 : List Int := [-1,-1,6,6,-1,6,1,6,1,-6,-1,-6]
private theorem k529_13 : ClosedSkeleton12 w529_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_14 : List Int := [1,6,6,1,1,6,1,6,1,-6,-1,-6]
private theorem k529_14 : ClosedSkeleton12 w529_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_15 : List Int := [-1,-1,6,6,1,6,1,6,1,-6,-1,-6]
private theorem k529_15 : ClosedSkeleton12 w529_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w529_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 28 (by decide +kernel))
private def w529_16 : List Int := [6,1,6,-1,6,6,1,6,1,-6,-1,-6]
private theorem k529_16 : ClosedSkeleton12 w529_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket529 : List (List Int) := [w529_0,w529_1,w529_2,w529_3,w529_4,w529_5,w529_6,w529_7,w529_8,w529_9,w529_10,w529_11,w529_12,w529_13,w529_14,w529_15,w529_16]
private theorem cov529 : dfaShardWords suffix529 6 = bucket529 := by decide +kernel
theorem close529 (v : List Int) (hv : v ∈ dfaShardWords suffix529 6) : ClosedSkeleton12 v := by
  rw [cov529] at hv
  simp only [bucket529,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k529_0
  · exact hv.symm ▸ k529_1
  · exact hv.symm ▸ k529_2
  · exact hv.symm ▸ k529_3
  · exact hv.symm ▸ k529_4
  · exact hv.symm ▸ k529_5
  · exact hv.symm ▸ k529_6
  · exact hv.symm ▸ k529_7
  · exact hv.symm ▸ k529_8
  · exact hv.symm ▸ k529_9
  · exact hv.symm ▸ k529_10
  · exact hv.symm ▸ k529_11
  · exact hv.symm ▸ k529_12
  · exact hv.symm ▸ k529_13
  · exact hv.symm ▸ k529_14
  · exact hv.symm ▸ k529_15
  · exact hv.symm ▸ k529_16
#print axioms close529
end AK3.Cost13.Batch
