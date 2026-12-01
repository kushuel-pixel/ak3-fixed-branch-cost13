import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix655 : List Int := [1,6,-1,-1,-6,-6]
private def w655_0 : List Int := [-6,-1,-1,-6,1,1,1,6,-1,-1,-6,-6]
private theorem k655_0 : ClosedSkeleton12 w655_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_1 : List Int := [6,-1,-6,-1,-6,1,1,6,-1,-1,-6,-6]
private theorem k655_1 : ClosedSkeleton12 w655_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_2 : List Int := [6,-1,6,-1,-6,1,1,6,-1,-1,-6,-6]
private theorem k655_2 : ClosedSkeleton12 w655_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_2 28 (by decide +kernel))
private def w655_3 : List Int := [1,6,-1,-1,6,1,1,6,-1,-1,-6,-6]
private theorem k655_3 : ClosedSkeleton12 w655_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_4 : List Int := [-6,-6,1,6,6,1,1,6,-1,-1,-6,-6]
private theorem k655_4 : ClosedSkeleton12 w655_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_4 28 (by decide +kernel))
private def w655_5 : List Int := [-6,-1,6,6,-1,-6,1,6,-1,-1,-6,-6]
private theorem k655_5 : ClosedSkeleton12 w655_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_5 28 (by decide +kernel))
private def w655_6 : List Int := [1,1,6,1,1,-6,1,6,-1,-1,-6,-6]
private theorem k655_6 : ClosedSkeleton12 w655_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_7 : List Int := [-1,6,1,-6,1,-6,1,6,-1,-1,-6,-6]
private theorem k655_7 : ClosedSkeleton12 w655_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_8 : List Int := [-1,6,1,6,1,-6,1,6,-1,-1,-6,-6]
private theorem k655_8 : ClosedSkeleton12 w655_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_9 : List Int := [1,-6,-6,-1,-6,-6,1,6,-1,-1,-6,-6]
private theorem k655_9 : ClosedSkeleton12 w655_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_10 : List Int := [1,-6,-1,-6,-1,6,1,6,-1,-1,-6,-6]
private theorem k655_10 : ClosedSkeleton12 w655_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_11 : List Int := [1,-6,1,-6,-1,6,1,6,-1,-1,-6,-6]
private theorem k655_11 : ClosedSkeleton12 w655_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_12 : List Int := [-1,-1,6,1,1,6,1,6,-1,-1,-6,-6]
private theorem k655_12 : ClosedSkeleton12 w655_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_13 : List Int := [6,1,-6,-6,1,6,1,6,-1,-1,-6,-6]
private theorem k655_13 : ClosedSkeleton12 w655_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_14 : List Int := [-1,-6,-6,-1,6,6,1,6,-1,-1,-6,-6]
private theorem k655_14 : ClosedSkeleton12 w655_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket655 : List (List Int) := [w655_0,w655_1,w655_2,w655_3,w655_4,w655_5,w655_6,w655_7,w655_8,w655_9,w655_10,w655_11,w655_12,w655_13,w655_14]
private theorem cov655 : dfaShardWords suffix655 6 = bucket655 := by decide +kernel
theorem close655 (v : List Int) (hv : v ∈ dfaShardWords suffix655 6) : ClosedSkeleton12 v := by
  rw [cov655] at hv
  simp only [bucket655,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k655_0
  · exact hv.symm ▸ k655_1
  · exact hv.symm ▸ k655_2
  · exact hv.symm ▸ k655_3
  · exact hv.symm ▸ k655_4
  · exact hv.symm ▸ k655_5
  · exact hv.symm ▸ k655_6
  · exact hv.symm ▸ k655_7
  · exact hv.symm ▸ k655_8
  · exact hv.symm ▸ k655_9
  · exact hv.symm ▸ k655_10
  · exact hv.symm ▸ k655_11
  · exact hv.symm ▸ k655_12
  · exact hv.symm ▸ k655_13
  · exact hv.symm ▸ k655_14
#print axioms close655
end AK3.Cost13.Batch
