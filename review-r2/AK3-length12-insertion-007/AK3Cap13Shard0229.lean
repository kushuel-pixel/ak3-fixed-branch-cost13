import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix229 : List Int := [1,-6,1,6,6,-1]
private def w229_0 : List Int := [-6,-6,1,1,1,1,1,-6,1,6,6,-1]
private theorem k229_0 : ClosedSkeleton12 w229_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_0 28 (by decide +kernel))
private def w229_1 : List Int := [6,1,1,-6,1,1,1,-6,1,6,6,-1]
private theorem k229_1 : ClosedSkeleton12 w229_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_1 28 (by decide +kernel))
private def w229_2 : List Int := [6,1,1,6,1,1,1,-6,1,6,6,-1]
private theorem k229_2 : ClosedSkeleton12 w229_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_3 : List Int := [-1,-6,-1,-1,-6,1,1,-6,1,6,6,-1]
private theorem k229_3 : ClosedSkeleton12 w229_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_4 : List Int := [-1,-1,-1,-6,-6,1,1,-6,1,6,6,-1]
private theorem k229_4 : ClosedSkeleton12 w229_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_5 : List Int := [1,1,1,-6,-6,1,1,-6,1,6,6,-1]
private theorem k229_5 : ClosedSkeleton12 w229_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_6 : List Int := [-6,-1,6,1,6,1,1,-6,1,6,6,-1]
private theorem k229_6 : ClosedSkeleton12 w229_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_6 28 (by decide +kernel))
private def w229_7 : List Int := [-1,-1,6,-1,-1,-6,1,-6,1,6,6,-1]
private theorem k229_7 : ClosedSkeleton12 w229_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_8 : List Int := [-1,6,-1,6,-1,-6,1,-6,1,6,6,-1]
private theorem k229_8 : ClosedSkeleton12 w229_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_9 : List Int := [1,-6,-1,-6,1,-6,1,-6,1,6,6,-1]
private theorem k229_9 : ClosedSkeleton12 w229_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_10 : List Int := [1,-6,1,-6,1,-6,1,-6,1,6,6,-1]
private theorem k229_10 : ClosedSkeleton12 w229_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_10 28 (by decide +kernel))
private def w229_11 : List Int := [6,-1,-1,-6,-6,-6,1,-6,1,6,6,-1]
private theorem k229_11 : ClosedSkeleton12 w229_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_12 : List Int := [-1,6,-1,-6,-1,6,1,-6,1,6,6,-1]
private theorem k229_12 : ClosedSkeleton12 w229_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_13 : List Int := [1,6,-1,6,-1,6,1,-6,1,6,6,-1]
private theorem k229_13 : ClosedSkeleton12 w229_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_14 : List Int := [-1,-6,-1,-6,1,6,1,-6,1,6,6,-1]
private theorem k229_14 : ClosedSkeleton12 w229_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_15 : List Int := [-6,1,6,6,1,6,1,-6,1,6,6,-1]
private theorem k229_15 : ClosedSkeleton12 w229_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_16 : List Int := [1,-6,-6,1,6,6,1,-6,1,6,6,-1]
private theorem k229_16 : ClosedSkeleton12 w229_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_17 : List Int := [6,-1,-1,6,6,6,1,-6,1,6,6,-1]
private theorem k229_17 : ClosedSkeleton12 w229_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket229 : List (List Int) := [w229_0,w229_1,w229_2,w229_3,w229_4,w229_5,w229_6,w229_7,w229_8,w229_9,w229_10,w229_11,w229_12,w229_13,w229_14,w229_15,w229_16,w229_17]
private theorem cov229 : dfaShardWords suffix229 6 = bucket229 := by decide +kernel
theorem close229 (v : List Int) (hv : v ∈ dfaShardWords suffix229 6) : ClosedSkeleton12 v := by
  rw [cov229] at hv
  simp only [bucket229,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k229_0
  · exact hv.symm ▸ k229_1
  · exact hv.symm ▸ k229_2
  · exact hv.symm ▸ k229_3
  · exact hv.symm ▸ k229_4
  · exact hv.symm ▸ k229_5
  · exact hv.symm ▸ k229_6
  · exact hv.symm ▸ k229_7
  · exact hv.symm ▸ k229_8
  · exact hv.symm ▸ k229_9
  · exact hv.symm ▸ k229_10
  · exact hv.symm ▸ k229_11
  · exact hv.symm ▸ k229_12
  · exact hv.symm ▸ k229_13
  · exact hv.symm ▸ k229_14
  · exact hv.symm ▸ k229_15
  · exact hv.symm ▸ k229_16
  · exact hv.symm ▸ k229_17
#print axioms close229
end AK3.Cost13.Batch
