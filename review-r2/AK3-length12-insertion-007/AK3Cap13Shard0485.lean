import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix485 : List Int := [6,6,6,6,6,1]
private def w485_0 : List Int := [-1,-1,6,-1,-1,-1,6,6,6,6,6,1]
private theorem k485_0 : ClosedSkeleton12 w485_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 28 (by decide +kernel))
private def w485_1 : List Int := [-1,6,-1,6,-1,-1,6,6,6,6,6,1]
private theorem k485_1 : ClosedSkeleton12 w485_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_1 28 (by decide +kernel))
private def w485_2 : List Int := [6,-1,-1,-6,-6,-1,6,6,6,6,6,1]
private theorem k485_2 : ClosedSkeleton12 w485_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_2 28 (by decide +kernel))
private def w485_3 : List Int := [-6,-6,-1,-1,6,-1,6,6,6,6,6,1]
private theorem k485_3 : ClosedSkeleton12 w485_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_4 : List Int := [-1,-1,6,1,1,1,6,6,6,6,6,1]
private theorem k485_4 : ClosedSkeleton12 w485_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 28 (by decide +kernel))
private def w485_5 : List Int := [6,1,-6,-6,1,1,6,6,6,6,6,1]
private theorem k485_5 : ClosedSkeleton12 w485_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_6 : List Int := [-1,-6,-6,-1,6,1,6,6,6,6,6,1]
private theorem k485_6 : ClosedSkeleton12 w485_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_7 : List Int := [-1,-6,-6,-6,-1,6,6,6,6,6,6,1]
private theorem k485_7 : ClosedSkeleton12 w485_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_8 : List Int := [6,6,-1,6,-1,6,6,6,6,6,6,1]
private theorem k485_8 : ClosedSkeleton12 w485_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_9 : List Int := [-1,6,6,6,-1,6,6,6,6,6,6,1]
private theorem k485_9 : ClosedSkeleton12 w485_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_9 28 (by decide +kernel))
private def w485_10 : List Int := [-6,-1,6,1,1,6,6,6,6,6,6,1]
private theorem k485_10 : ClosedSkeleton12 w485_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 28 (by decide +kernel))
private def w485_11 : List Int := [-1,-1,-6,-1,6,6,6,6,6,6,6,1]
private theorem k485_11 : ClosedSkeleton12 w485_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_12 : List Int := [-1,-1,-6,1,6,6,6,6,6,6,6,1]
private theorem k485_12 : ClosedSkeleton12 w485_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_12 28 (by decide +kernel))
def bucket485 : List (List Int) := [w485_0,w485_1,w485_2,w485_3,w485_4,w485_5,w485_6,w485_7,w485_8,w485_9,w485_10,w485_11,w485_12]
private theorem cov485 : dfaShardWords suffix485 6 = bucket485 := by decide +kernel
theorem close485 (v : List Int) (hv : v ∈ dfaShardWords suffix485 6) : ClosedSkeleton12 v := by
  rw [cov485] at hv
  simp only [bucket485,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k485_0
  · exact hv.symm ▸ k485_1
  · exact hv.symm ▸ k485_2
  · exact hv.symm ▸ k485_3
  · exact hv.symm ▸ k485_4
  · exact hv.symm ▸ k485_5
  · exact hv.symm ▸ k485_6
  · exact hv.symm ▸ k485_7
  · exact hv.symm ▸ k485_8
  · exact hv.symm ▸ k485_9
  · exact hv.symm ▸ k485_10
  · exact hv.symm ▸ k485_11
  · exact hv.symm ▸ k485_12
#print axioms close485
end AK3.Cost13.Batch
