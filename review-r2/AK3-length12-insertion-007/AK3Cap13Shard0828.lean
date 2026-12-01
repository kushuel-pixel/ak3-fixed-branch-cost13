import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix828 : List Int := [-1,-1,6,1,1,6]
private def w828_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-1,6,1,1,6]
private theorem k828_0 : ClosedSkeleton12 w828_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w828_1 : List Int := [6,-1,6,-1,-1,-1,-1,-1,6,1,1,6]
private theorem k828_1 : ClosedSkeleton12 w828_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 28 (by decide +kernel))
private def w828_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-1,6,1,1,6]
private theorem k828_2 : ClosedSkeleton12 w828_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_2 28 (by decide +kernel))
private def w828_3 : List Int := [-6,1,1,1,-6,-1,-1,-1,6,1,1,6]
private theorem k828_3 : ClosedSkeleton12 w828_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_3 28 (by decide +kernel))
private def w828_4 : List Int := [1,1,-6,1,-6,-1,-1,-1,6,1,1,6]
private theorem k828_4 : ClosedSkeleton12 w828_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 28 (by decide +kernel))
private def w828_5 : List Int := [-1,-6,1,6,6,-1,-1,-1,6,1,1,6]
private theorem k828_5 : ClosedSkeleton12 w828_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w828_6 : List Int := [6,6,6,6,-1,-6,-1,-1,6,1,1,6]
private theorem k828_6 : ClosedSkeleton12 w828_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w828_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-1,6,1,1,6]
private theorem k828_7 : ClosedSkeleton12 w828_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_7 28 (by decide +kernel))
private def w828_8 : List Int := [6,6,6,6,-1,6,-1,-1,6,1,1,6]
private theorem k828_8 : ClosedSkeleton12 w828_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_8 28 (by decide +kernel))
private def w828_9 : List Int := [-6,-6,-1,6,6,6,-1,-1,6,1,1,6]
private theorem k828_9 : ClosedSkeleton12 w828_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket828 : List (List Int) := [w828_0,w828_1,w828_2,w828_3,w828_4,w828_5,w828_6,w828_7,w828_8,w828_9]
private theorem cov828 : dfaShardWords suffix828 6 = bucket828 := by decide +kernel
theorem close828 (v : List Int) (hv : v ∈ dfaShardWords suffix828 6) : ClosedSkeleton12 v := by
  rw [cov828] at hv
  simp only [bucket828,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k828_0
  · exact hv.symm ▸ k828_1
  · exact hv.symm ▸ k828_2
  · exact hv.symm ▸ k828_3
  · exact hv.symm ▸ k828_4
  · exact hv.symm ▸ k828_5
  · exact hv.symm ▸ k828_6
  · exact hv.symm ▸ k828_7
  · exact hv.symm ▸ k828_8
  · exact hv.symm ▸ k828_9
#print axioms close828
end AK3.Cost13.Batch
