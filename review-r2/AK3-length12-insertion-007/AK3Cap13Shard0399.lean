import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix399 : List Int := [1,1,-6,-6,-6,1]
private def w399_0 : List Int := [-1,-6,1,6,1,1,1,1,-6,-6,-6,1]
private theorem k399_0 : ClosedSkeleton12 w399_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 28 (by decide +kernel))
private def w399_1 : List Int := [-1,-1,-6,-6,-6,1,1,1,-6,-6,-6,1]
private theorem k399_1 : ClosedSkeleton12 w399_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_1 28 (by decide +kernel))
private def w399_2 : List Int := [1,6,6,-1,6,1,1,1,-6,-6,-6,1]
private theorem k399_2 : ClosedSkeleton12 w399_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_3 : List Int := [1,6,6,1,6,1,1,1,-6,-6,-6,1]
private theorem k399_3 : ClosedSkeleton12 w399_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_3 28 (by decide +kernel))
private def w399_4 : List Int := [-1,-1,6,6,6,1,1,1,-6,-6,-6,1]
private theorem k399_4 : ClosedSkeleton12 w399_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_4 28 (by decide +kernel))
private def w399_5 : List Int := [-1,6,-1,-1,-1,-6,1,1,-6,-6,-6,1]
private theorem k399_5 : ClosedSkeleton12 w399_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_6 : List Int := [-1,6,1,1,1,-6,1,1,-6,-6,-6,1]
private theorem k399_6 : ClosedSkeleton12 w399_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_7 : List Int := [-1,-6,-1,-1,-1,6,1,1,-6,-6,-6,1]
private theorem k399_7 : ClosedSkeleton12 w399_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_8 : List Int := [-1,-1,-1,-6,-1,6,1,1,-6,-6,-6,1]
private theorem k399_8 : ClosedSkeleton12 w399_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_8 28 (by decide +kernel))
private def w399_9 : List Int := [1,1,1,-6,-1,6,1,1,-6,-6,-6,1]
private theorem k399_9 : ClosedSkeleton12 w399_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_10 : List Int := [-1,-6,1,1,1,6,1,1,-6,-6,-6,1]
private theorem k399_10 : ClosedSkeleton12 w399_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_11 : List Int := [-6,-1,6,6,6,6,1,1,-6,-6,-6,1]
private theorem k399_11 : ClosedSkeleton12 w399_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_11 28 (by decide +kernel))
def bucket399 : List (List Int) := [w399_0,w399_1,w399_2,w399_3,w399_4,w399_5,w399_6,w399_7,w399_8,w399_9,w399_10,w399_11]
private theorem cov399 : dfaShardWords suffix399 6 = bucket399 := by decide +kernel
theorem close399 (v : List Int) (hv : v ∈ dfaShardWords suffix399 6) : ClosedSkeleton12 v := by
  rw [cov399] at hv
  simp only [bucket399,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k399_0
  · exact hv.symm ▸ k399_1
  · exact hv.symm ▸ k399_2
  · exact hv.symm ▸ k399_3
  · exact hv.symm ▸ k399_4
  · exact hv.symm ▸ k399_5
  · exact hv.symm ▸ k399_6
  · exact hv.symm ▸ k399_7
  · exact hv.symm ▸ k399_8
  · exact hv.symm ▸ k399_9
  · exact hv.symm ▸ k399_10
  · exact hv.symm ▸ k399_11
#print axioms close399
end AK3.Cost13.Batch
