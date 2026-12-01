import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix36 : List Int := [1,1,1,-6,-1,-1]
private def w36_0 : List Int := [1,-6,-6,1,1,1,1,1,1,-6,-1,-1]
private theorem k36_0 : ClosedSkeleton12 w36_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_0 28 (by decide +kernel))
private def w36_1 : List Int := [6,-1,-1,6,1,1,1,1,1,-6,-1,-1]
private theorem k36_1 : ClosedSkeleton12 w36_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w36_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_1 28 (by decide +kernel))
private def w36_2 : List Int := [-6,1,-6,-1,-6,1,1,1,1,-6,-1,-1]
private theorem k36_2 : ClosedSkeleton12 w36_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_3 : List Int := [6,1,-6,1,-6,1,1,1,1,-6,-1,-1]
private theorem k36_3 : ClosedSkeleton12 w36_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_4 : List Int := [-6,-1,-6,-1,6,1,1,1,1,-6,-1,-1]
private theorem k36_4 : ClosedSkeleton12 w36_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_5 : List Int := [-1,6,1,1,6,1,1,1,1,-6,-1,-1]
private theorem k36_5 : ClosedSkeleton12 w36_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_6 : List Int := [-1,-1,-6,-1,-1,-6,1,1,1,-6,-1,-1]
private theorem k36_6 : ClosedSkeleton12 w36_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_7 : List Int := [-1,-1,-6,1,1,-6,1,1,1,-6,-1,-1]
private theorem k36_7 : ClosedSkeleton12 w36_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_8 : List Int := [1,1,1,1,-6,-6,1,1,1,-6,-1,-1]
private theorem k36_8 : ClosedSkeleton12 w36_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_9 : List Int := [-6,-6,-6,-1,-1,6,1,1,1,-6,-1,-1]
private theorem k36_9 : ClosedSkeleton12 w36_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_10 : List Int := [6,6,6,-1,-1,6,1,1,1,-6,-1,-1]
private theorem k36_10 : ClosedSkeleton12 w36_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_11 : List Int := [-6,-1,-6,-6,-1,6,1,1,1,-6,-1,-1]
private theorem k36_11 : ClosedSkeleton12 w36_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_12 : List Int := [-1,-6,1,6,1,6,1,1,1,-6,-1,-1]
private theorem k36_12 : ClosedSkeleton12 w36_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_13 : List Int := [1,6,6,-1,6,6,1,1,1,-6,-1,-1]
private theorem k36_13 : ClosedSkeleton12 w36_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_14 : List Int := [1,6,6,1,6,6,1,1,1,-6,-1,-1]
private theorem k36_14 : ClosedSkeleton12 w36_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w36_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_14 28 (by decide +kernel))
private def w36_15 : List Int := [-1,-1,6,6,6,6,1,1,1,-6,-1,-1]
private theorem k36_15 : ClosedSkeleton12 w36_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w36_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 28 (by decide +kernel))
def bucket36 : List (List Int) := [w36_0,w36_1,w36_2,w36_3,w36_4,w36_5,w36_6,w36_7,w36_8,w36_9,w36_10,w36_11,w36_12,w36_13,w36_14,w36_15]
private theorem cov36 : dfaShardWords suffix36 6 = bucket36 := by decide +kernel
theorem close36 (v : List Int) (hv : v ∈ dfaShardWords suffix36 6) : ClosedSkeleton12 v := by
  rw [cov36] at hv
  simp only [bucket36,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k36_0
  · exact hv.symm ▸ k36_1
  · exact hv.symm ▸ k36_2
  · exact hv.symm ▸ k36_3
  · exact hv.symm ▸ k36_4
  · exact hv.symm ▸ k36_5
  · exact hv.symm ▸ k36_6
  · exact hv.symm ▸ k36_7
  · exact hv.symm ▸ k36_8
  · exact hv.symm ▸ k36_9
  · exact hv.symm ▸ k36_10
  · exact hv.symm ▸ k36_11
  · exact hv.symm ▸ k36_12
  · exact hv.symm ▸ k36_13
  · exact hv.symm ▸ k36_14
  · exact hv.symm ▸ k36_15
#print axioms close36
end AK3.Cost13.Batch
