import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix514 : List Int := [-6,-1,-1,-6,-1,-6]
private def w514_0 : List Int := [6,6,-1,-1,-1,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_0 : ClosedSkeleton12 w514_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_1 : List Int := [-1,6,6,-1,-1,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_1 : ClosedSkeleton12 w514_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_2 : List Int := [-6,-1,6,1,-6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_2 : ClosedSkeleton12 w514_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_2 28 (by decide +kernel))
private def w514_3 : List Int := [6,-1,-6,1,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_3 : ClosedSkeleton12 w514_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_4 : List Int := [6,-1,6,1,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_4 : ClosedSkeleton12 w514_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 28 (by decide +kernel))
private def w514_5 : List Int := [-1,-1,-1,6,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_5 : ClosedSkeleton12 w514_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_6 : List Int := [1,1,1,6,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_6 : ClosedSkeleton12 w514_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_7 : List Int := [-1,6,6,1,1,1,-6,-1,-1,-6,-1,-6]
private theorem k514_7 : ClosedSkeleton12 w514_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_8 : List Int := [-6,-6,-6,-6,1,1,-6,-1,-1,-6,-1,-6]
private theorem k514_8 : ClosedSkeleton12 w514_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_9 : List Int := [-6,1,6,-1,-6,1,-6,-1,-1,-6,-1,-6]
private theorem k514_9 : ClosedSkeleton12 w514_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 28 (by decide +kernel))
private def w514_10 : List Int := [-6,1,6,1,-6,1,-6,-1,-1,-6,-1,-6]
private theorem k514_10 : ClosedSkeleton12 w514_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_11 : List Int := [6,1,-6,-1,6,1,-6,-1,-1,-6,-1,-6]
private theorem k514_11 : ClosedSkeleton12 w514_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_12 : List Int := [-1,-6,1,6,-1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_12 : ClosedSkeleton12 w514_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 28 (by decide +kernel))
private def w514_13 : List Int := [-6,-6,-6,1,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_13 : ClosedSkeleton12 w514_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_14 : List Int := [6,6,6,1,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_14 : ClosedSkeleton12 w514_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_15 : List Int := [1,-6,-1,6,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_15 : ClosedSkeleton12 w514_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_15 28 (by decide +kernel))
private def w514_16 : List Int := [1,-6,1,6,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_16 : ClosedSkeleton12 w514_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_17 : List Int := [-6,1,1,-6,-6,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_17 : ClosedSkeleton12 w514_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_18 : List Int := [1,1,-6,-6,-6,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_18 : ClosedSkeleton12 w514_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket514 : List (List Int) := [w514_0,w514_1,w514_2,w514_3,w514_4,w514_5,w514_6,w514_7,w514_8,w514_9,w514_10,w514_11,w514_12,w514_13,w514_14,w514_15,w514_16,w514_17,w514_18]
private theorem cov514 : dfaShardWords suffix514 6 = bucket514 := by decide +kernel
theorem close514 (v : List Int) (hv : v ∈ dfaShardWords suffix514 6) : ClosedSkeleton12 v := by
  rw [cov514] at hv
  simp only [bucket514,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k514_0
  · exact hv.symm ▸ k514_1
  · exact hv.symm ▸ k514_2
  · exact hv.symm ▸ k514_3
  · exact hv.symm ▸ k514_4
  · exact hv.symm ▸ k514_5
  · exact hv.symm ▸ k514_6
  · exact hv.symm ▸ k514_7
  · exact hv.symm ▸ k514_8
  · exact hv.symm ▸ k514_9
  · exact hv.symm ▸ k514_10
  · exact hv.symm ▸ k514_11
  · exact hv.symm ▸ k514_12
  · exact hv.symm ▸ k514_13
  · exact hv.symm ▸ k514_14
  · exact hv.symm ▸ k514_15
  · exact hv.symm ▸ k514_16
  · exact hv.symm ▸ k514_17
  · exact hv.symm ▸ k514_18
#print axioms close514
end AK3.Cost13.Batch
