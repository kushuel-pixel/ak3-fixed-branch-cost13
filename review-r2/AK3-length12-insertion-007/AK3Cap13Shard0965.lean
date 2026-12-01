import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix965 : List Int := [6,-1,6,6,6,6]
private def w965_0 : List Int := [6,-1,-6,-6,-1,-1,6,-1,6,6,6,6]
private theorem k965_0 : ClosedSkeleton12 w965_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_1 : List Int := [6,-1,6,6,-1,-1,6,-1,6,6,6,6]
private theorem k965_1 : ClosedSkeleton12 w965_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w965_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w965_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_1 28 (by decide +kernel))
private def w965_2 : List Int := [1,-6,-6,1,-6,-1,6,-1,6,6,6,6]
private theorem k965_2 : ClosedSkeleton12 w965_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_3 : List Int := [1,6,1,-6,1,1,6,-1,6,6,6,6]
private theorem k965_3 : ClosedSkeleton12 w965_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_4 : List Int := [-6,-6,1,1,-6,1,6,-1,6,6,6,6]
private theorem k965_4 : ClosedSkeleton12 w965_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_5 : List Int := [6,1,1,-6,-6,1,6,-1,6,6,6,6]
private theorem k965_5 : ClosedSkeleton12 w965_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_6 : List Int := [-6,-6,1,1,6,1,6,-1,6,6,6,6]
private theorem k965_6 : ClosedSkeleton12 w965_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_7 : List Int := [6,1,1,6,6,1,6,-1,6,6,6,6]
private theorem k965_7 : ClosedSkeleton12 w965_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_8 : List Int := [-6,-1,6,-1,-1,6,6,-1,6,6,6,6]
private theorem k965_8 : ClosedSkeleton12 w965_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_9 : List Int := [1,-6,-6,-6,-1,6,6,-1,6,6,6,6]
private theorem k965_9 : ClosedSkeleton12 w965_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_10 : List Int := [1,6,6,6,-1,6,6,-1,6,6,6,6]
private theorem k965_10 : ClosedSkeleton12 w965_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_11 : List Int := [-1,-6,-6,-6,1,6,6,-1,6,6,6,6]
private theorem k965_11 : ClosedSkeleton12 w965_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_12 : List Int := [6,6,-1,6,1,6,6,-1,6,6,6,6]
private theorem k965_12 : ClosedSkeleton12 w965_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_13 : List Int := [-1,6,6,6,1,6,6,-1,6,6,6,6]
private theorem k965_13 : ClosedSkeleton12 w965_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w965_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w965_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_13 28 (by decide +kernel))
private def w965_14 : List Int := [-6,-1,-1,-1,6,6,6,-1,6,6,6,6]
private theorem k965_14 : ClosedSkeleton12 w965_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_15 : List Int := [-6,1,1,1,6,6,6,-1,6,6,6,6]
private theorem k965_15 : ClosedSkeleton12 w965_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_16 : List Int := [1,1,-6,1,6,6,6,-1,6,6,6,6]
private theorem k965_16 : ClosedSkeleton12 w965_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket965 : List (List Int) := [w965_0,w965_1,w965_2,w965_3,w965_4,w965_5,w965_6,w965_7,w965_8,w965_9,w965_10,w965_11,w965_12,w965_13,w965_14,w965_15,w965_16]
private theorem cov965 : dfaShardWords suffix965 6 = bucket965 := by decide +kernel
theorem close965 (v : List Int) (hv : v ∈ dfaShardWords suffix965 6) : ClosedSkeleton12 v := by
  rw [cov965] at hv
  simp only [bucket965,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k965_0
  · exact hv.symm ▸ k965_1
  · exact hv.symm ▸ k965_2
  · exact hv.symm ▸ k965_3
  · exact hv.symm ▸ k965_4
  · exact hv.symm ▸ k965_5
  · exact hv.symm ▸ k965_6
  · exact hv.symm ▸ k965_7
  · exact hv.symm ▸ k965_8
  · exact hv.symm ▸ k965_9
  · exact hv.symm ▸ k965_10
  · exact hv.symm ▸ k965_11
  · exact hv.symm ▸ k965_12
  · exact hv.symm ▸ k965_13
  · exact hv.symm ▸ k965_14
  · exact hv.symm ▸ k965_15
  · exact hv.symm ▸ k965_16
#print axioms close965
end AK3.Cost13.Batch
