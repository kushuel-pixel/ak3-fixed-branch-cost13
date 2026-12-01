import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix431 : List Int := [6,6,6,-1,6,1]
private def w431_0 : List Int := [1,6,6,-1,-1,-1,6,6,6,-1,6,1]
private theorem k431_0 : ClosedSkeleton12 w431_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_1 : List Int := [-1,-1,6,6,-1,-1,6,6,6,-1,6,1]
private theorem k431_1 : ClosedSkeleton12 w431_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_2 : List Int := [-6,-1,6,-1,-6,-1,6,6,6,-1,6,1]
private theorem k431_2 : ClosedSkeleton12 w431_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_3 : List Int := [1,-6,-6,-6,-6,-1,6,6,6,-1,6,1]
private theorem k431_3 : ClosedSkeleton12 w431_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_4 : List Int := [6,1,6,-1,6,-1,6,6,6,-1,6,1]
private theorem k431_4 : ClosedSkeleton12 w431_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_5 : List Int := [1,6,6,1,1,1,6,6,6,-1,6,1]
private theorem k431_5 : ClosedSkeleton12 w431_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w431_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_5 28 (by decide +kernel))
private def w431_6 : List Int := [-1,-1,6,6,1,1,6,6,6,-1,6,1]
private theorem k431_6 : ClosedSkeleton12 w431_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w431_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_6 28 (by decide +kernel))
private def w431_7 : List Int := [-6,-1,6,-1,-6,1,6,6,6,-1,6,1]
private theorem k431_7 : ClosedSkeleton12 w431_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_8 : List Int := [1,-6,-6,-6,-6,1,6,6,6,-1,6,1]
private theorem k431_8 : ClosedSkeleton12 w431_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w431_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_8 28 (by decide +kernel))
private def w431_9 : List Int := [6,1,6,-1,6,1,6,6,6,-1,6,1]
private theorem k431_9 : ClosedSkeleton12 w431_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_9 28 (by decide +kernel))
private def w431_10 : List Int := [6,1,-6,-6,-1,6,6,6,6,-1,6,1]
private theorem k431_10 : ClosedSkeleton12 w431_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_11 : List Int := [-1,6,-1,6,1,6,6,6,6,-1,6,1]
private theorem k431_11 : ClosedSkeleton12 w431_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_12 : List Int := [1,1,1,1,6,6,6,6,6,-1,6,1]
private theorem k431_12 : ClosedSkeleton12 w431_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket431 : List (List Int) := [w431_0,w431_1,w431_2,w431_3,w431_4,w431_5,w431_6,w431_7,w431_8,w431_9,w431_10,w431_11,w431_12]
private theorem cov431 : dfaShardWords suffix431 6 = bucket431 := by decide +kernel
theorem close431 (v : List Int) (hv : v ∈ dfaShardWords suffix431 6) : ClosedSkeleton12 v := by
  rw [cov431] at hv
  simp only [bucket431,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k431_0
  · exact hv.symm ▸ k431_1
  · exact hv.symm ▸ k431_2
  · exact hv.symm ▸ k431_3
  · exact hv.symm ▸ k431_4
  · exact hv.symm ▸ k431_5
  · exact hv.symm ▸ k431_6
  · exact hv.symm ▸ k431_7
  · exact hv.symm ▸ k431_8
  · exact hv.symm ▸ k431_9
  · exact hv.symm ▸ k431_10
  · exact hv.symm ▸ k431_11
  · exact hv.symm ▸ k431_12
#print axioms close431
end AK3.Cost13.Batch
