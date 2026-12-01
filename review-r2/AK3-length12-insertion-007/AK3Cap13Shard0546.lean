import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix546 : List Int := [-1,6,-1,6,-1,-6]
private def w546_0 : List Int := [-6,1,-6,-1,-1,-1,-1,6,-1,6,-1,-6]
private theorem k546_0 : ClosedSkeleton12 w546_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_1 : List Int := [1,6,1,-6,-6,-1,-1,6,-1,6,-1,-6]
private theorem k546_1 : ClosedSkeleton12 w546_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_2 : List Int := [-1,-1,6,1,6,-1,-1,6,-1,6,-1,-6]
private theorem k546_2 : ClosedSkeleton12 w546_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_3 : List Int := [1,1,6,6,-1,-6,-1,6,-1,6,-1,-6]
private theorem k546_3 : ClosedSkeleton12 w546_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_4 : List Int := [-1,6,6,1,1,-6,-1,6,-1,6,-1,-6]
private theorem k546_4 : ClosedSkeleton12 w546_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_5 : List Int := [-6,-6,-6,-6,1,-6,-1,6,-1,6,-1,-6]
private theorem k546_5 : ClosedSkeleton12 w546_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w546_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w546_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w546_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w546_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w546_5 28 (by decide +kernel))
private def w546_6 : List Int := [-6,1,6,-1,-6,-6,-1,6,-1,6,-1,-6]
private theorem k546_6 : ClosedSkeleton12 w546_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_7 : List Int := [-6,1,6,1,-6,-6,-1,6,-1,6,-1,-6]
private theorem k546_7 : ClosedSkeleton12 w546_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_8 : List Int := [-6,-1,-1,6,-1,6,-1,6,-1,6,-1,-6]
private theorem k546_8 : ClosedSkeleton12 w546_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_9 : List Int := [-6,-1,-1,6,1,6,-1,6,-1,6,-1,-6]
private theorem k546_9 : ClosedSkeleton12 w546_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_10 : List Int := [-1,-6,1,1,6,6,-1,6,-1,6,-1,-6]
private theorem k546_10 : ClosedSkeleton12 w546_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket546 : List (List Int) := [w546_0,w546_1,w546_2,w546_3,w546_4,w546_5,w546_6,w546_7,w546_8,w546_9,w546_10]
private theorem cov546 : dfaShardWords suffix546 6 = bucket546 := by decide +kernel
theorem close546 (v : List Int) (hv : v ∈ dfaShardWords suffix546 6) : ClosedSkeleton12 v := by
  rw [cov546] at hv
  simp only [bucket546,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k546_0
  · exact hv.symm ▸ k546_1
  · exact hv.symm ▸ k546_2
  · exact hv.symm ▸ k546_3
  · exact hv.symm ▸ k546_4
  · exact hv.symm ▸ k546_5
  · exact hv.symm ▸ k546_6
  · exact hv.symm ▸ k546_7
  · exact hv.symm ▸ k546_8
  · exact hv.symm ▸ k546_9
  · exact hv.symm ▸ k546_10
#print axioms close546
end AK3.Cost13.Batch
