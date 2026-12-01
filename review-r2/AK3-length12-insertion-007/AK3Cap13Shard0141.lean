import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix141 : List Int := [-1,6,-1,-6,-6,-1]
private def w141_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,6,-1,-6,-6,-1]
private theorem k141_0 : ClosedSkeleton12 w141_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 28 (by decide +kernel))
private def w141_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_1 : ClosedSkeleton12 w141_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_2 : List Int := [-1,6,1,1,-6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_2 : ClosedSkeleton12 w141_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_3 : List Int := [1,6,1,1,6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_3 : ClosedSkeleton12 w141_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_4 : List Int := [6,1,6,1,6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_4 : ClosedSkeleton12 w141_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_5 : List Int := [6,-1,-6,-6,-1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_5 : ClosedSkeleton12 w141_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w141_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_5 28 (by decide +kernel))
private def w141_6 : List Int := [6,-1,6,6,-1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_6 : ClosedSkeleton12 w141_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_7 : List Int := [6,1,1,1,1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_7 : ClosedSkeleton12 w141_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_8 : List Int := [-1,-6,1,-6,1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_8 : ClosedSkeleton12 w141_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_9 : List Int := [1,-6,-6,1,-6,-6,-1,6,-1,-6,-6,-1]
private theorem k141_9 : ClosedSkeleton12 w141_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_10 : List Int := [-1,-1,6,-1,-1,6,-1,6,-1,-6,-6,-1]
private theorem k141_10 : ClosedSkeleton12 w141_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_11 : List Int := [-1,6,-1,6,-1,6,-1,6,-1,-6,-6,-1]
private theorem k141_11 : ClosedSkeleton12 w141_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_12 : List Int := [1,-6,-1,-6,1,6,-1,6,-1,-6,-6,-1]
private theorem k141_12 : ClosedSkeleton12 w141_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w141_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_12 28 (by decide +kernel))
private def w141_13 : List Int := [1,-6,1,-6,1,6,-1,6,-1,-6,-6,-1]
private theorem k141_13 : ClosedSkeleton12 w141_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_14 : List Int := [-6,-6,-1,-1,6,6,-1,6,-1,-6,-6,-1]
private theorem k141_14 : ClosedSkeleton12 w141_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket141 : List (List Int) := [w141_0,w141_1,w141_2,w141_3,w141_4,w141_5,w141_6,w141_7,w141_8,w141_9,w141_10,w141_11,w141_12,w141_13,w141_14]
private theorem cov141 : dfaShardWords suffix141 6 = bucket141 := by decide +kernel
theorem close141 (v : List Int) (hv : v ∈ dfaShardWords suffix141 6) : ClosedSkeleton12 v := by
  rw [cov141] at hv
  simp only [bucket141,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k141_0
  · exact hv.symm ▸ k141_1
  · exact hv.symm ▸ k141_2
  · exact hv.symm ▸ k141_3
  · exact hv.symm ▸ k141_4
  · exact hv.symm ▸ k141_5
  · exact hv.symm ▸ k141_6
  · exact hv.symm ▸ k141_7
  · exact hv.symm ▸ k141_8
  · exact hv.symm ▸ k141_9
  · exact hv.symm ▸ k141_10
  · exact hv.symm ▸ k141_11
  · exact hv.symm ▸ k141_12
  · exact hv.symm ▸ k141_13
  · exact hv.symm ▸ k141_14
#print axioms close141
end AK3.Cost13.Batch
