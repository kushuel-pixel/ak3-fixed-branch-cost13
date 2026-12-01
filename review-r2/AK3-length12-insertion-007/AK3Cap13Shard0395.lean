import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix395 : List Int := [6,6,1,-6,-6,1]
private def w395_0 : List Int := [-1,-6,-6,-6,1,1,6,6,1,-6,-6,1]
private theorem k395_0 : ClosedSkeleton12 w395_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_1 : List Int := [6,6,-1,6,1,1,6,6,1,-6,-6,1]
private theorem k395_1 : ClosedSkeleton12 w395_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_2 : List Int := [-1,6,6,6,1,1,6,6,1,-6,-6,1]
private theorem k395_2 : ClosedSkeleton12 w395_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_3 : List Int := [6,-1,-1,-1,-6,1,6,6,1,-6,-6,1]
private theorem k395_3 : ClosedSkeleton12 w395_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_3 28 (by decide +kernel))
private def w395_4 : List Int := [6,1,1,1,-6,1,6,6,1,-6,-6,1]
private theorem k395_4 : ClosedSkeleton12 w395_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w395_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_4 28 (by decide +kernel))
private def w395_5 : List Int := [-1,-6,1,-6,-6,1,6,6,1,-6,-6,1]
private theorem k395_5 : ClosedSkeleton12 w395_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_6 : List Int := [-6,-1,-1,-1,6,1,6,6,1,-6,-6,1]
private theorem k395_6 : ClosedSkeleton12 w395_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_7 : List Int := [-6,1,1,1,6,1,6,6,1,-6,-6,1]
private theorem k395_7 : ClosedSkeleton12 w395_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_8 : List Int := [1,1,-6,1,6,1,6,6,1,-6,-6,1]
private theorem k395_8 : ClosedSkeleton12 w395_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_9 : List Int := [1,6,6,-1,-1,6,6,6,1,-6,-6,1]
private theorem k395_9 : ClosedSkeleton12 w395_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_10 : List Int := [-1,-1,6,6,-1,6,6,6,1,-6,-6,1]
private theorem k395_10 : ClosedSkeleton12 w395_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_11 : List Int := [1,6,6,1,1,6,6,6,1,-6,-6,1]
private theorem k395_11 : ClosedSkeleton12 w395_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w395_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_11 28 (by decide +kernel))
private def w395_12 : List Int := [-1,-1,6,6,1,6,6,6,1,-6,-6,1]
private theorem k395_12 : ClosedSkeleton12 w395_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_13 : List Int := [6,1,6,-1,6,6,6,6,1,-6,-6,1]
private theorem k395_13 : ClosedSkeleton12 w395_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket395 : List (List Int) := [w395_0,w395_1,w395_2,w395_3,w395_4,w395_5,w395_6,w395_7,w395_8,w395_9,w395_10,w395_11,w395_12,w395_13]
private theorem cov395 : dfaShardWords suffix395 6 = bucket395 := by decide +kernel
theorem close395 (v : List Int) (hv : v ∈ dfaShardWords suffix395 6) : ClosedSkeleton12 v := by
  rw [cov395] at hv
  simp only [bucket395,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k395_0
  · exact hv.symm ▸ k395_1
  · exact hv.symm ▸ k395_2
  · exact hv.symm ▸ k395_3
  · exact hv.symm ▸ k395_4
  · exact hv.symm ▸ k395_5
  · exact hv.symm ▸ k395_6
  · exact hv.symm ▸ k395_7
  · exact hv.symm ▸ k395_8
  · exact hv.symm ▸ k395_9
  · exact hv.symm ▸ k395_10
  · exact hv.symm ▸ k395_11
  · exact hv.symm ▸ k395_12
  · exact hv.symm ▸ k395_13
#print axioms close395
end AK3.Cost13.Batch
