import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix41 : List Int := [-6,-6,1,-6,-1,-1]
private def w41_0 : List Int := [6,6,-1,6,6,-1,-6,-6,1,-6,-1,-1]
private theorem k41_0 : ClosedSkeleton12 w41_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_0 28 (by decide +kernel))
private def w41_1 : List Int := [-1,6,6,6,6,-1,-6,-6,1,-6,-1,-1]
private theorem k41_1 : ClosedSkeleton12 w41_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_1 28 (by decide +kernel))
private def w41_2 : List Int := [-6,1,1,-6,1,1,-6,-6,1,-6,-1,-1]
private theorem k41_2 : ClosedSkeleton12 w41_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_2 28 (by decide +kernel))
private def w41_3 : List Int := [1,1,-6,-6,1,1,-6,-6,1,-6,-1,-1]
private theorem k41_3 : ClosedSkeleton12 w41_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 28 (by decide +kernel))
private def w41_4 : List Int := [-1,6,-1,-1,-6,1,-6,-6,1,-6,-1,-1]
private theorem k41_4 : ClosedSkeleton12 w41_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_5 : List Int := [-6,-1,-6,1,-6,1,-6,-6,1,-6,-1,-1]
private theorem k41_5 : ClosedSkeleton12 w41_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_5 28 (by decide +kernel))
private def w41_6 : List Int := [-1,6,-1,-1,6,1,-6,-6,1,-6,-1,-1]
private theorem k41_6 : ClosedSkeleton12 w41_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_7 : List Int := [-6,-1,-6,1,6,1,-6,-6,1,-6,-1,-1]
private theorem k41_7 : ClosedSkeleton12 w41_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_7 28 (by decide +kernel))
private def w41_8 : List Int := [1,-6,-1,-6,-1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_8 : ClosedSkeleton12 w41_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_9 : List Int := [1,-6,1,-6,-1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_9 : ClosedSkeleton12 w41_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_10 : List Int := [-1,-1,6,1,1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_10 : ClosedSkeleton12 w41_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 28 (by decide +kernel))
private def w41_11 : List Int := [6,1,-6,-6,1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_11 : ClosedSkeleton12 w41_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket41 : List (List Int) := [w41_0,w41_1,w41_2,w41_3,w41_4,w41_5,w41_6,w41_7,w41_8,w41_9,w41_10,w41_11]
private theorem cov41 : dfaShardWords suffix41 6 = bucket41 := by decide +kernel
theorem close41 (v : List Int) (hv : v ∈ dfaShardWords suffix41 6) : ClosedSkeleton12 v := by
  rw [cov41] at hv
  simp only [bucket41,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k41_0
  · exact hv.symm ▸ k41_1
  · exact hv.symm ▸ k41_2
  · exact hv.symm ▸ k41_3
  · exact hv.symm ▸ k41_4
  · exact hv.symm ▸ k41_5
  · exact hv.symm ▸ k41_6
  · exact hv.symm ▸ k41_7
  · exact hv.symm ▸ k41_8
  · exact hv.symm ▸ k41_9
  · exact hv.symm ▸ k41_10
  · exact hv.symm ▸ k41_11
#print axioms close41
end AK3.Cost13.Batch
