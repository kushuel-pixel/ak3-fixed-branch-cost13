import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix296 : List Int := [-6,-6,-6,-6,1,1]
private def w296_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,-6,-6,-6,1,1]
private theorem k296_0 : ClosedSkeleton12 w296_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_1 : List Int := [-6,-6,-1,6,-1,-1,-6,-6,-6,-6,1,1]
private theorem k296_1 : ClosedSkeleton12 w296_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_2 : List Int := [-1,-1,6,1,-6,-1,-6,-6,-6,-6,1,1]
private theorem k296_2 : ClosedSkeleton12 w296_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_2 28 (by decide +kernel))
private def w296_3 : List Int := [6,1,-6,-6,-6,-1,-6,-6,-6,-6,1,1]
private theorem k296_3 : ClosedSkeleton12 w296_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w296_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_3 28 (by decide +kernel))
private def w296_4 : List Int := [1,6,1,6,6,-1,-6,-6,-6,-6,1,1]
private theorem k296_4 : ClosedSkeleton12 w296_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_5 : List Int := [6,1,6,6,6,-1,-6,-6,-6,-6,1,1]
private theorem k296_5 : ClosedSkeleton12 w296_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_6 : List Int := [6,-1,-6,-6,-6,1,-6,-6,-6,-6,1,1]
private theorem k296_6 : ClosedSkeleton12 w296_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_7 : List Int := [6,-1,6,6,6,1,-6,-6,-6,-6,1,1]
private theorem k296_7 : ClosedSkeleton12 w296_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_8 : List Int := [6,6,-1,-1,-1,-6,-6,-6,-6,-6,1,1]
private theorem k296_8 : ClosedSkeleton12 w296_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_8 28 (by decide +kernel))
private def w296_9 : List Int := [-1,6,6,-1,-1,-6,-6,-6,-6,-6,1,1]
private theorem k296_9 : ClosedSkeleton12 w296_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_10 : List Int := [6,6,1,1,1,-6,-6,-6,-6,-6,1,1]
private theorem k296_10 : ClosedSkeleton12 w296_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_11 : List Int := [1,1,6,6,1,-6,-6,-6,-6,-6,1,1]
private theorem k296_11 : ClosedSkeleton12 w296_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_12 : List Int := [-6,-1,6,1,-6,-6,-6,-6,-6,-6,1,1]
private theorem k296_12 : ClosedSkeleton12 w296_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket296 : List (List Int) := [w296_0,w296_1,w296_2,w296_3,w296_4,w296_5,w296_6,w296_7,w296_8,w296_9,w296_10,w296_11,w296_12]
private theorem cov296 : dfaShardWords suffix296 6 = bucket296 := by decide +kernel
theorem close296 (v : List Int) (hv : v ∈ dfaShardWords suffix296 6) : ClosedSkeleton12 v := by
  rw [cov296] at hv
  simp only [bucket296,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k296_0
  · exact hv.symm ▸ k296_1
  · exact hv.symm ▸ k296_2
  · exact hv.symm ▸ k296_3
  · exact hv.symm ▸ k296_4
  · exact hv.symm ▸ k296_5
  · exact hv.symm ▸ k296_6
  · exact hv.symm ▸ k296_7
  · exact hv.symm ▸ k296_8
  · exact hv.symm ▸ k296_9
  · exact hv.symm ▸ k296_10
  · exact hv.symm ▸ k296_11
  · exact hv.symm ▸ k296_12
#print axioms close296
end AK3.Cost13.Batch
