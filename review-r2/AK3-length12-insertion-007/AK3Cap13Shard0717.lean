import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix717 : List Int := [-1,6,1,-6,-6,-6]
private def w717_0 : List Int := [-1,-1,-6,-1,-1,-1,-1,6,1,-6,-6,-6]
private theorem k717_0 : ClosedSkeleton12 w717_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_1 : List Int := [1,1,1,1,-6,-1,-1,6,1,-6,-6,-6]
private theorem k717_1 : ClosedSkeleton12 w717_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_2 : List Int := [-1,-6,-6,-6,-1,-6,-1,6,1,-6,-6,-6]
private theorem k717_2 : ClosedSkeleton12 w717_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_3 : List Int := [6,6,-1,6,-1,-6,-1,6,1,-6,-6,-6]
private theorem k717_3 : ClosedSkeleton12 w717_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_4 : List Int := [-1,6,6,6,-1,-6,-1,6,1,-6,-6,-6]
private theorem k717_4 : ClosedSkeleton12 w717_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_5 : List Int := [-6,-1,6,1,1,-6,-1,6,1,-6,-6,-6]
private theorem k717_5 : ClosedSkeleton12 w717_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w717_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w717_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w717_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w717_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w717_5 28 (by decide +kernel))
private def w717_6 : List Int := [1,-6,-1,-6,-6,-6,-1,6,1,-6,-6,-6]
private theorem k717_6 : ClosedSkeleton12 w717_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_7 : List Int := [1,-6,1,-6,-6,-6,-1,6,1,-6,-6,-6]
private theorem k717_7 : ClosedSkeleton12 w717_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_8 : List Int := [1,6,-1,-1,-1,6,-1,6,1,-6,-6,-6]
private theorem k717_8 : ClosedSkeleton12 w717_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_9 : List Int := [-6,-6,1,6,-1,6,-1,6,1,-6,-6,-6]
private theorem k717_9 : ClosedSkeleton12 w717_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_10 : List Int := [1,6,1,1,1,6,-1,6,1,-6,-6,-6]
private theorem k717_10 : ClosedSkeleton12 w717_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_11 : List Int := [6,1,6,1,1,6,-1,6,1,-6,-6,-6]
private theorem k717_11 : ClosedSkeleton12 w717_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_12 : List Int := [-6,-6,-6,1,6,6,-1,6,1,-6,-6,-6]
private theorem k717_12 : ClosedSkeleton12 w717_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_13 : List Int := [6,6,6,1,6,6,-1,6,1,-6,-6,-6]
private theorem k717_13 : ClosedSkeleton12 w717_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_14 : List Int := [1,-6,-1,6,6,6,-1,6,1,-6,-6,-6]
private theorem k717_14 : ClosedSkeleton12 w717_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_15 : List Int := [1,-6,1,6,6,6,-1,6,1,-6,-6,-6]
private theorem k717_15 : ClosedSkeleton12 w717_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket717 : List (List Int) := [w717_0,w717_1,w717_2,w717_3,w717_4,w717_5,w717_6,w717_7,w717_8,w717_9,w717_10,w717_11,w717_12,w717_13,w717_14,w717_15]
private theorem cov717 : dfaShardWords suffix717 6 = bucket717 := by decide +kernel
theorem close717 (v : List Int) (hv : v ∈ dfaShardWords suffix717 6) : ClosedSkeleton12 v := by
  rw [cov717] at hv
  simp only [bucket717,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k717_0
  · exact hv.symm ▸ k717_1
  · exact hv.symm ▸ k717_2
  · exact hv.symm ▸ k717_3
  · exact hv.symm ▸ k717_4
  · exact hv.symm ▸ k717_5
  · exact hv.symm ▸ k717_6
  · exact hv.symm ▸ k717_7
  · exact hv.symm ▸ k717_8
  · exact hv.symm ▸ k717_9
  · exact hv.symm ▸ k717_10
  · exact hv.symm ▸ k717_11
  · exact hv.symm ▸ k717_12
  · exact hv.symm ▸ k717_13
  · exact hv.symm ▸ k717_14
  · exact hv.symm ▸ k717_15
#print axioms close717
end AK3.Cost13.Batch
