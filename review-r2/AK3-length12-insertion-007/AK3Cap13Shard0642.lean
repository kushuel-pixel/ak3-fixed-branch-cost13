import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix642 : List Int := [1,1,6,6,1,-6]
private def w642_0 : List Int := [1,-6,-6,1,1,1,1,1,6,6,1,-6]
private theorem k642_0 : ClosedSkeleton12 w642_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_1 : List Int := [6,-1,-1,6,1,1,1,1,6,6,1,-6]
private theorem k642_1 : ClosedSkeleton12 w642_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_1 28 (by decide +kernel))
private def w642_2 : List Int := [-6,1,-6,-1,-6,1,1,1,6,6,1,-6]
private theorem k642_2 : ClosedSkeleton12 w642_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_3 : List Int := [6,1,-6,1,-6,1,1,1,6,6,1,-6]
private theorem k642_3 : ClosedSkeleton12 w642_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_4 : List Int := [-6,-1,-6,-1,6,1,1,1,6,6,1,-6]
private theorem k642_4 : ClosedSkeleton12 w642_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 28 (by decide +kernel))
private def w642_5 : List Int := [-1,6,1,1,6,1,1,1,6,6,1,-6]
private theorem k642_5 : ClosedSkeleton12 w642_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_5 28 (by decide +kernel))
private def w642_6 : List Int := [-1,-1,-6,-1,-1,-6,1,1,6,6,1,-6]
private theorem k642_6 : ClosedSkeleton12 w642_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_7 : List Int := [-1,-1,-6,1,1,-6,1,1,6,6,1,-6]
private theorem k642_7 : ClosedSkeleton12 w642_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 28 (by decide +kernel))
private def w642_8 : List Int := [1,1,1,1,-6,-6,1,1,6,6,1,-6]
private theorem k642_8 : ClosedSkeleton12 w642_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_9 : List Int := [-6,-6,-6,-1,-1,6,1,1,6,6,1,-6]
private theorem k642_9 : ClosedSkeleton12 w642_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_10 : List Int := [6,6,6,-1,-1,6,1,1,6,6,1,-6]
private theorem k642_10 : ClosedSkeleton12 w642_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_11 : List Int := [-6,-1,-6,-6,-1,6,1,1,6,6,1,-6]
private theorem k642_11 : ClosedSkeleton12 w642_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_11 28 (by decide +kernel))
private def w642_12 : List Int := [-1,-6,1,6,1,6,1,1,6,6,1,-6]
private theorem k642_12 : ClosedSkeleton12 w642_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_13 : List Int := [1,6,6,-1,6,6,1,1,6,6,1,-6]
private theorem k642_13 : ClosedSkeleton12 w642_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 28 (by decide +kernel))
private def w642_14 : List Int := [1,6,6,1,6,6,1,1,6,6,1,-6]
private theorem k642_14 : ClosedSkeleton12 w642_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_14 28 (by decide +kernel))
private def w642_15 : List Int := [-1,-1,6,6,6,6,1,1,6,6,1,-6]
private theorem k642_15 : ClosedSkeleton12 w642_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket642 : List (List Int) := [w642_0,w642_1,w642_2,w642_3,w642_4,w642_5,w642_6,w642_7,w642_8,w642_9,w642_10,w642_11,w642_12,w642_13,w642_14,w642_15]
private theorem cov642 : dfaShardWords suffix642 6 = bucket642 := by decide +kernel
theorem close642 (v : List Int) (hv : v ∈ dfaShardWords suffix642 6) : ClosedSkeleton12 v := by
  rw [cov642] at hv
  simp only [bucket642,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k642_0
  · exact hv.symm ▸ k642_1
  · exact hv.symm ▸ k642_2
  · exact hv.symm ▸ k642_3
  · exact hv.symm ▸ k642_4
  · exact hv.symm ▸ k642_5
  · exact hv.symm ▸ k642_6
  · exact hv.symm ▸ k642_7
  · exact hv.symm ▸ k642_8
  · exact hv.symm ▸ k642_9
  · exact hv.symm ▸ k642_10
  · exact hv.symm ▸ k642_11
  · exact hv.symm ▸ k642_12
  · exact hv.symm ▸ k642_13
  · exact hv.symm ▸ k642_14
  · exact hv.symm ▸ k642_15
#print axioms close642
end AK3.Cost13.Batch
