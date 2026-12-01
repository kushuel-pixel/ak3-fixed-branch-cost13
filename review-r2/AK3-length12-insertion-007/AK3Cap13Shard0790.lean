import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix790 : List Int := [1,6,-1,6,-1,6]
private def w790_0 : List Int := [-6,1,-6,1,1,1,1,6,-1,6,-1,6]
private theorem k790_0 : ClosedSkeleton12 w790_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_0 28 (by decide +kernel))
private def w790_1 : List Int := [-6,-6,1,-6,1,1,1,6,-1,6,-1,6]
private theorem k790_1 : ClosedSkeleton12 w790_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_2 : List Int := [1,1,6,-1,-6,1,1,6,-1,6,-1,6]
private theorem k790_2 : ClosedSkeleton12 w790_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w790_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 28 (by decide +kernel))
private def w790_3 : List Int := [1,6,-1,-6,-6,1,1,6,-1,6,-1,6]
private theorem k790_3 : ClosedSkeleton12 w790_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w790_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 28 (by decide +kernel))
private def w790_4 : List Int := [-1,-1,6,-1,6,1,1,6,-1,6,-1,6]
private theorem k790_4 : ClosedSkeleton12 w790_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_5 : List Int := [-1,6,-1,6,6,1,1,6,-1,6,-1,6]
private theorem k790_5 : ClosedSkeleton12 w790_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_6 : List Int := [1,1,6,6,-1,-6,1,6,-1,6,-1,6]
private theorem k790_6 : ClosedSkeleton12 w790_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w790_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 28 (by decide +kernel))
private def w790_7 : List Int := [-1,6,6,1,1,-6,1,6,-1,6,-1,6]
private theorem k790_7 : ClosedSkeleton12 w790_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_8 : List Int := [-6,-6,-6,-6,1,-6,1,6,-1,6,-1,6]
private theorem k790_8 : ClosedSkeleton12 w790_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_9 : List Int := [-6,1,6,-1,-6,-6,1,6,-1,6,-1,6]
private theorem k790_9 : ClosedSkeleton12 w790_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_10 : List Int := [-6,1,6,1,-6,-6,1,6,-1,6,-1,6]
private theorem k790_10 : ClosedSkeleton12 w790_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_11 : List Int := [-6,-1,-1,6,-1,6,1,6,-1,6,-1,6]
private theorem k790_11 : ClosedSkeleton12 w790_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_11 28 (by decide +kernel))
private def w790_12 : List Int := [-6,-1,-1,6,1,6,1,6,-1,6,-1,6]
private theorem k790_12 : ClosedSkeleton12 w790_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_13 : List Int := [-1,-6,1,1,6,6,1,6,-1,6,-1,6]
private theorem k790_13 : ClosedSkeleton12 w790_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_13 28 (by decide +kernel))
def bucket790 : List (List Int) := [w790_0,w790_1,w790_2,w790_3,w790_4,w790_5,w790_6,w790_7,w790_8,w790_9,w790_10,w790_11,w790_12,w790_13]
private theorem cov790 : dfaShardWords suffix790 6 = bucket790 := by decide +kernel
theorem close790 (v : List Int) (hv : v ∈ dfaShardWords suffix790 6) : ClosedSkeleton12 v := by
  rw [cov790] at hv
  simp only [bucket790,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k790_0
  · exact hv.symm ▸ k790_1
  · exact hv.symm ▸ k790_2
  · exact hv.symm ▸ k790_3
  · exact hv.symm ▸ k790_4
  · exact hv.symm ▸ k790_5
  · exact hv.symm ▸ k790_6
  · exact hv.symm ▸ k790_7
  · exact hv.symm ▸ k790_8
  · exact hv.symm ▸ k790_9
  · exact hv.symm ▸ k790_10
  · exact hv.symm ▸ k790_11
  · exact hv.symm ▸ k790_12
  · exact hv.symm ▸ k790_13
#print axioms close790
end AK3.Cost13.Batch
