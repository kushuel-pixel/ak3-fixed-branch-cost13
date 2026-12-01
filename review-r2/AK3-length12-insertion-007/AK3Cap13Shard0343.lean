import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix343 : List Int := [-6,-1,6,-1,-6,1]
private def w343_0 : List Int := [6,-1,-6,-1,-1,-1,-6,-1,6,-1,-6,1]
private theorem k343_0 : ClosedSkeleton12 w343_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_1 : List Int := [6,-1,6,-1,-1,-1,-6,-1,6,-1,-6,1]
private theorem k343_1 : ClosedSkeleton12 w343_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,-1,6,-1,-6,1]
private theorem k343_2 : ClosedSkeleton12 w343_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_3 : List Int := [-6,1,1,1,-6,-1,-6,-1,6,-1,-6,1]
private theorem k343_3 : ClosedSkeleton12 w343_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_4 : List Int := [1,1,-6,1,-6,-1,-6,-1,6,-1,-6,1]
private theorem k343_4 : ClosedSkeleton12 w343_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_5 : List Int := [-1,-6,1,6,6,-1,-6,-1,6,-1,-6,1]
private theorem k343_5 : ClosedSkeleton12 w343_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_6 : List Int := [6,-1,-6,1,1,1,-6,-1,6,-1,-6,1]
private theorem k343_6 : ClosedSkeleton12 w343_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_7 : List Int := [6,-1,6,1,1,1,-6,-1,6,-1,-6,1]
private theorem k343_7 : ClosedSkeleton12 w343_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_8 : List Int := [-1,-1,-1,6,1,1,-6,-1,6,-1,-6,1]
private theorem k343_8 : ClosedSkeleton12 w343_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_9 : List Int := [1,1,1,6,1,1,-6,-1,6,-1,-6,1]
private theorem k343_9 : ClosedSkeleton12 w343_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w343_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w343_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w343_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w343_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w343_9 28 (by decide +kernel))
private def w343_10 : List Int := [-1,-1,6,1,-6,1,-6,-1,6,-1,-6,1]
private theorem k343_10 : ClosedSkeleton12 w343_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_11 : List Int := [6,1,-6,-6,-6,1,-6,-1,6,-1,-6,1]
private theorem k343_11 : ClosedSkeleton12 w343_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_12 : List Int := [1,6,1,6,6,1,-6,-1,6,-1,-6,1]
private theorem k343_12 : ClosedSkeleton12 w343_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_13 : List Int := [6,1,6,6,6,1,-6,-1,6,-1,-6,1]
private theorem k343_13 : ClosedSkeleton12 w343_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_14 : List Int := [6,6,6,6,-1,-6,-6,-1,6,-1,-6,1]
private theorem k343_14 : ClosedSkeleton12 w343_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,-1,6,-1,-6,1]
private theorem k343_15 : ClosedSkeleton12 w343_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket343 : List (List Int) := [w343_0,w343_1,w343_2,w343_3,w343_4,w343_5,w343_6,w343_7,w343_8,w343_9,w343_10,w343_11,w343_12,w343_13,w343_14,w343_15]
private theorem cov343 : dfaShardWords suffix343 6 = bucket343 := by decide +kernel
theorem close343 (v : List Int) (hv : v ∈ dfaShardWords suffix343 6) : ClosedSkeleton12 v := by
  rw [cov343] at hv
  simp only [bucket343,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k343_0
  · exact hv.symm ▸ k343_1
  · exact hv.symm ▸ k343_2
  · exact hv.symm ▸ k343_3
  · exact hv.symm ▸ k343_4
  · exact hv.symm ▸ k343_5
  · exact hv.symm ▸ k343_6
  · exact hv.symm ▸ k343_7
  · exact hv.symm ▸ k343_8
  · exact hv.symm ▸ k343_9
  · exact hv.symm ▸ k343_10
  · exact hv.symm ▸ k343_11
  · exact hv.symm ▸ k343_12
  · exact hv.symm ▸ k343_13
  · exact hv.symm ▸ k343_14
  · exact hv.symm ▸ k343_15
#print axioms close343
end AK3.Cost13.Batch
