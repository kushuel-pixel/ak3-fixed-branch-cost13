import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix961 : List Int := [1,6,1,6,6,6]
private def w961_0 : List Int := [-1,-1,-6,1,1,1,1,6,1,6,6,6]
private theorem k961_0 : ClosedSkeleton12 w961_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_1 : List Int := [1,1,1,1,-6,1,1,6,1,6,6,6]
private theorem k961_1 : ClosedSkeleton12 w961_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_1 28 (by decide +kernel))
private def w961_2 : List Int := [-1,-6,-6,-6,-1,-6,1,6,1,6,6,6]
private theorem k961_2 : ClosedSkeleton12 w961_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 28 (by decide +kernel))
private def w961_3 : List Int := [6,6,-1,6,-1,-6,1,6,1,6,6,6]
private theorem k961_3 : ClosedSkeleton12 w961_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_4 : List Int := [-1,6,6,6,-1,-6,1,6,1,6,6,6]
private theorem k961_4 : ClosedSkeleton12 w961_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_5 : List Int := [-6,-1,6,1,1,-6,1,6,1,6,6,6]
private theorem k961_5 : ClosedSkeleton12 w961_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_6 : List Int := [1,-6,-1,-6,-6,-6,1,6,1,6,6,6]
private theorem k961_6 : ClosedSkeleton12 w961_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_7 : List Int := [1,-6,1,-6,-6,-6,1,6,1,6,6,6]
private theorem k961_7 : ClosedSkeleton12 w961_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_7 28 (by decide +kernel))
private def w961_8 : List Int := [1,6,-1,-1,-1,6,1,6,1,6,6,6]
private theorem k961_8 : ClosedSkeleton12 w961_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_9 : List Int := [-6,-6,1,6,-1,6,1,6,1,6,6,6]
private theorem k961_9 : ClosedSkeleton12 w961_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_10 : List Int := [1,6,1,1,1,6,1,6,1,6,6,6]
private theorem k961_10 : ClosedSkeleton12 w961_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_11 : List Int := [6,1,6,1,1,6,1,6,1,6,6,6]
private theorem k961_11 : ClosedSkeleton12 w961_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_12 : List Int := [-6,-6,-6,1,6,6,1,6,1,6,6,6]
private theorem k961_12 : ClosedSkeleton12 w961_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_13 : List Int := [6,6,6,1,6,6,1,6,1,6,6,6]
private theorem k961_13 : ClosedSkeleton12 w961_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w961_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_13 28 (by decide +kernel))
private def w961_14 : List Int := [1,-6,-1,6,6,6,1,6,1,6,6,6]
private theorem k961_14 : ClosedSkeleton12 w961_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_15 : List Int := [1,-6,1,6,6,6,1,6,1,6,6,6]
private theorem k961_15 : ClosedSkeleton12 w961_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket961 : List (List Int) := [w961_0,w961_1,w961_2,w961_3,w961_4,w961_5,w961_6,w961_7,w961_8,w961_9,w961_10,w961_11,w961_12,w961_13,w961_14,w961_15]
private theorem cov961 : dfaShardWords suffix961 6 = bucket961 := by decide +kernel
theorem close961 (v : List Int) (hv : v ∈ dfaShardWords suffix961 6) : ClosedSkeleton12 v := by
  rw [cov961] at hv
  simp only [bucket961,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k961_0
  · exact hv.symm ▸ k961_1
  · exact hv.symm ▸ k961_2
  · exact hv.symm ▸ k961_3
  · exact hv.symm ▸ k961_4
  · exact hv.symm ▸ k961_5
  · exact hv.symm ▸ k961_6
  · exact hv.symm ▸ k961_7
  · exact hv.symm ▸ k961_8
  · exact hv.symm ▸ k961_9
  · exact hv.symm ▸ k961_10
  · exact hv.symm ▸ k961_11
  · exact hv.symm ▸ k961_12
  · exact hv.symm ▸ k961_13
  · exact hv.symm ▸ k961_14
  · exact hv.symm ▸ k961_15
#print axioms close961
end AK3.Cost13.Batch
