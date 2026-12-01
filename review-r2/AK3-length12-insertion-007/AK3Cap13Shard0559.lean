import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix559 : List Int := [-6,-1,6,6,-1,-6]
private def w559_0 : List Int := [1,6,-1,-1,-1,-1,-6,-1,6,6,-1,-6]
private theorem k559_0 : ClosedSkeleton12 w559_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_0 28 (by decide +kernel))
private def w559_1 : List Int := [-6,-6,1,6,-1,-1,-6,-1,6,6,-1,-6]
private theorem k559_1 : ClosedSkeleton12 w559_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,-1,6,6,-1,-6]
private theorem k559_2 : ClosedSkeleton12 w559_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_3 : List Int := [-1,-1,-6,1,-6,-1,-6,-1,6,6,-1,-6]
private theorem k559_3 : ClosedSkeleton12 w559_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_4 : List Int := [-6,-6,-6,1,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_4 : ClosedSkeleton12 w559_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_5 : List Int := [6,6,6,1,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_5 : ClosedSkeleton12 w559_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_6 : List Int := [1,-6,-1,6,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_6 : ClosedSkeleton12 w559_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_7 : List Int := [1,-6,1,6,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_7 : ClosedSkeleton12 w559_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_7 28 (by decide +kernel))
private def w559_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,-1,6,6,-1,-6]
private theorem k559_8 : ClosedSkeleton12 w559_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w559_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_8 28 (by decide +kernel))
private def w559_9 : List Int := [6,-1,-1,-6,1,-6,-6,-1,6,6,-1,-6]
private theorem k559_9 : ClosedSkeleton12 w559_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,-1,6,6,-1,-6]
private theorem k559_10 : ClosedSkeleton12 w559_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 28 (by decide +kernel))
private def w559_11 : List Int := [-1,6,1,1,-6,-6,-6,-1,6,6,-1,-6]
private theorem k559_11 : ClosedSkeleton12 w559_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket559 : List (List Int) := [w559_0,w559_1,w559_2,w559_3,w559_4,w559_5,w559_6,w559_7,w559_8,w559_9,w559_10,w559_11]
private theorem cov559 : dfaShardWords suffix559 6 = bucket559 := by decide +kernel
theorem close559 (v : List Int) (hv : v ∈ dfaShardWords suffix559 6) : ClosedSkeleton12 v := by
  rw [cov559] at hv
  simp only [bucket559,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k559_0
  · exact hv.symm ▸ k559_1
  · exact hv.symm ▸ k559_2
  · exact hv.symm ▸ k559_3
  · exact hv.symm ▸ k559_4
  · exact hv.symm ▸ k559_5
  · exact hv.symm ▸ k559_6
  · exact hv.symm ▸ k559_7
  · exact hv.symm ▸ k559_8
  · exact hv.symm ▸ k559_9
  · exact hv.symm ▸ k559_10
  · exact hv.symm ▸ k559_11
#print axioms close559
end AK3.Cost13.Batch
