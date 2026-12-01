import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix719 : List Int := [6,6,1,-6,-6,-6]
private def w719_0 : List Int := [1,-6,-6,-1,-1,-1,6,6,1,-6,-6,-6]
private theorem k719_0 : ClosedSkeleton12 w719_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_1 : List Int := [-6,1,-6,1,-6,-1,6,6,1,-6,-6,-6]
private theorem k719_1 : ClosedSkeleton12 w719_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_2 : List Int := [-6,-6,1,-6,-6,-1,6,6,1,-6,-6,-6]
private theorem k719_2 : ClosedSkeleton12 w719_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_3 : List Int := [6,-1,-6,-1,6,-1,6,6,1,-6,-6,-6]
private theorem k719_3 : ClosedSkeleton12 w719_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_4 : List Int := [6,-1,6,-1,6,-1,6,6,1,-6,-6,-6]
private theorem k719_4 : ClosedSkeleton12 w719_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_5 : List Int := [1,-6,-6,1,1,1,6,6,1,-6,-6,-6]
private theorem k719_5 : ClosedSkeleton12 w719_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_5 28 (by decide +kernel))
private def w719_6 : List Int := [6,-1,-1,6,1,1,6,6,1,-6,-6,-6]
private theorem k719_6 : ClosedSkeleton12 w719_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_7 : List Int := [-6,1,-6,-1,-6,1,6,6,1,-6,-6,-6]
private theorem k719_7 : ClosedSkeleton12 w719_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_7 28 (by decide +kernel))
private def w719_8 : List Int := [6,1,-6,1,-6,1,6,6,1,-6,-6,-6]
private theorem k719_8 : ClosedSkeleton12 w719_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_9 : List Int := [-6,-1,-6,-1,6,1,6,6,1,-6,-6,-6]
private theorem k719_9 : ClosedSkeleton12 w719_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_9 28 (by decide +kernel))
private def w719_10 : List Int := [-1,6,1,1,6,1,6,6,1,-6,-6,-6]
private theorem k719_10 : ClosedSkeleton12 w719_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_11 : List Int := [-6,-6,-6,-1,-1,6,6,6,1,-6,-6,-6]
private theorem k719_11 : ClosedSkeleton12 w719_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 28 (by decide +kernel))
private def w719_12 : List Int := [6,6,6,-1,-1,6,6,6,1,-6,-6,-6]
private theorem k719_12 : ClosedSkeleton12 w719_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_13 : List Int := [-6,-1,-6,-6,-1,6,6,6,1,-6,-6,-6]
private theorem k719_13 : ClosedSkeleton12 w719_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_14 : List Int := [-1,-6,1,6,1,6,6,6,1,-6,-6,-6]
private theorem k719_14 : ClosedSkeleton12 w719_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 28 (by decide +kernel))
private def w719_15 : List Int := [1,6,6,-1,6,6,6,6,1,-6,-6,-6]
private theorem k719_15 : ClosedSkeleton12 w719_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_15 28 (by decide +kernel))
private def w719_16 : List Int := [1,6,6,1,6,6,6,6,1,-6,-6,-6]
private theorem k719_16 : ClosedSkeleton12 w719_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_17 : List Int := [-1,-1,6,6,6,6,6,6,1,-6,-6,-6]
private theorem k719_17 : ClosedSkeleton12 w719_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket719 : List (List Int) := [w719_0,w719_1,w719_2,w719_3,w719_4,w719_5,w719_6,w719_7,w719_8,w719_9,w719_10,w719_11,w719_12,w719_13,w719_14,w719_15,w719_16,w719_17]
private theorem cov719 : dfaShardWords suffix719 6 = bucket719 := by decide +kernel
theorem close719 (v : List Int) (hv : v ∈ dfaShardWords suffix719 6) : ClosedSkeleton12 v := by
  rw [cov719] at hv
  simp only [bucket719,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k719_0
  · exact hv.symm ▸ k719_1
  · exact hv.symm ▸ k719_2
  · exact hv.symm ▸ k719_3
  · exact hv.symm ▸ k719_4
  · exact hv.symm ▸ k719_5
  · exact hv.symm ▸ k719_6
  · exact hv.symm ▸ k719_7
  · exact hv.symm ▸ k719_8
  · exact hv.symm ▸ k719_9
  · exact hv.symm ▸ k719_10
  · exact hv.symm ▸ k719_11
  · exact hv.symm ▸ k719_12
  · exact hv.symm ▸ k719_13
  · exact hv.symm ▸ k719_14
  · exact hv.symm ▸ k719_15
  · exact hv.symm ▸ k719_16
  · exact hv.symm ▸ k719_17
#print axioms close719
end AK3.Cost13.Batch
