import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix430 : List Int := [1,6,6,-1,6,1]
private def w430_0 : List Int := [-6,-6,-6,1,1,1,1,6,6,-1,6,1]
private theorem k430_0 : ClosedSkeleton12 w430_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_1 : List Int := [6,6,6,1,1,1,1,6,6,-1,6,1]
private theorem k430_1 : ClosedSkeleton12 w430_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_1 28 (by decide +kernel))
private def w430_2 : List Int := [1,-6,-1,6,1,1,1,6,6,-1,6,1]
private theorem k430_2 : ClosedSkeleton12 w430_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_2 28 (by decide +kernel))
private def w430_3 : List Int := [1,-6,1,6,1,1,1,6,6,-1,6,1]
private theorem k430_3 : ClosedSkeleton12 w430_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_4 : List Int := [-6,1,1,-6,-6,1,1,6,6,-1,6,1]
private theorem k430_4 : ClosedSkeleton12 w430_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_4 28 (by decide +kernel))
private def w430_5 : List Int := [1,1,-6,-6,-6,1,1,6,6,-1,6,1]
private theorem k430_5 : ClosedSkeleton12 w430_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_6 : List Int := [6,6,1,1,6,1,1,6,6,-1,6,1]
private theorem k430_6 : ClosedSkeleton12 w430_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_7 : List Int := [1,1,6,6,6,1,1,6,6,-1,6,1]
private theorem k430_7 : ClosedSkeleton12 w430_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_8 : List Int := [6,-1,-6,-1,-1,-6,1,6,6,-1,6,1]
private theorem k430_8 : ClosedSkeleton12 w430_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_9 : List Int := [6,-1,6,-1,-1,-6,1,6,6,-1,6,1]
private theorem k430_9 : ClosedSkeleton12 w430_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_10 : List Int := [-6,-6,-1,-6,1,-6,1,6,6,-1,6,1]
private theorem k430_10 : ClosedSkeleton12 w430_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_11 : List Int := [-6,-6,-1,6,1,-6,1,6,6,-1,6,1]
private theorem k430_11 : ClosedSkeleton12 w430_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_11 28 (by decide +kernel))
private def w430_12 : List Int := [-6,-1,-1,-1,-6,-6,1,6,6,-1,6,1]
private theorem k430_12 : ClosedSkeleton12 w430_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_12 28 (by decide +kernel))
private def w430_13 : List Int := [-6,1,1,1,-6,-6,1,6,6,-1,6,1]
private theorem k430_13 : ClosedSkeleton12 w430_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_14 : List Int := [1,1,-6,1,-6,-6,1,6,6,-1,6,1]
private theorem k430_14 : ClosedSkeleton12 w430_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 28 (by decide +kernel))
private def w430_15 : List Int := [6,-1,-1,-1,6,6,1,6,6,-1,6,1]
private theorem k430_15 : ClosedSkeleton12 w430_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_15 28 (by decide +kernel))
private def w430_16 : List Int := [6,1,1,1,6,6,1,6,6,-1,6,1]
private theorem k430_16 : ClosedSkeleton12 w430_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket430 : List (List Int) := [w430_0,w430_1,w430_2,w430_3,w430_4,w430_5,w430_6,w430_7,w430_8,w430_9,w430_10,w430_11,w430_12,w430_13,w430_14,w430_15,w430_16]
private theorem cov430 : dfaShardWords suffix430 6 = bucket430 := by decide +kernel
theorem close430 (v : List Int) (hv : v ∈ dfaShardWords suffix430 6) : ClosedSkeleton12 v := by
  rw [cov430] at hv
  simp only [bucket430,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k430_0
  · exact hv.symm ▸ k430_1
  · exact hv.symm ▸ k430_2
  · exact hv.symm ▸ k430_3
  · exact hv.symm ▸ k430_4
  · exact hv.symm ▸ k430_5
  · exact hv.symm ▸ k430_6
  · exact hv.symm ▸ k430_7
  · exact hv.symm ▸ k430_8
  · exact hv.symm ▸ k430_9
  · exact hv.symm ▸ k430_10
  · exact hv.symm ▸ k430_11
  · exact hv.symm ▸ k430_12
  · exact hv.symm ▸ k430_13
  · exact hv.symm ▸ k430_14
  · exact hv.symm ▸ k430_15
  · exact hv.symm ▸ k430_16
#print axioms close430
end AK3.Cost13.Batch
