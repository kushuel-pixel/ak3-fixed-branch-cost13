import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix442 : List Int := [-6,-1,-6,1,6,1]
private def w442_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,-1,-6,1,6,1]
private theorem k442_0 : ClosedSkeleton12 w442_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_1 : List Int := [1,1,6,1,-6,-1,-6,-1,-6,1,6,1]
private theorem k442_1 : ClosedSkeleton12 w442_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_2 : List Int := [-1,6,1,-6,-6,-1,-6,-1,-6,1,6,1]
private theorem k442_2 : ClosedSkeleton12 w442_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_3 : List Int := [1,1,6,1,6,-1,-6,-1,-6,1,6,1]
private theorem k442_3 : ClosedSkeleton12 w442_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_4 : List Int := [-1,6,1,6,6,-1,-6,-1,-6,1,6,1]
private theorem k442_4 : ClosedSkeleton12 w442_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_5 : List Int := [-6,-1,-6,1,1,1,-6,-1,-6,1,6,1]
private theorem k442_5 : ClosedSkeleton12 w442_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_6 : List Int := [-1,-1,6,-1,-6,1,-6,-1,-6,1,6,1]
private theorem k442_6 : ClosedSkeleton12 w442_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w442_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w442_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w442_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w442_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w442_6 28 (by decide +kernel))
private def w442_7 : List Int := [1,6,-1,6,6,1,-6,-1,-6,1,6,1]
private theorem k442_7 : ClosedSkeleton12 w442_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,-1,-6,1,6,1]
private theorem k442_8 : ClosedSkeleton12 w442_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,-1,-6,1,6,1]
private theorem k442_9 : ClosedSkeleton12 w442_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket442 : List (List Int) := [w442_0,w442_1,w442_2,w442_3,w442_4,w442_5,w442_6,w442_7,w442_8,w442_9]
private theorem cov442 : dfaShardWords suffix442 6 = bucket442 := by decide +kernel
theorem close442 (v : List Int) (hv : v ∈ dfaShardWords suffix442 6) : ClosedSkeleton12 v := by
  rw [cov442] at hv
  simp only [bucket442,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k442_0
  · exact hv.symm ▸ k442_1
  · exact hv.symm ▸ k442_2
  · exact hv.symm ▸ k442_3
  · exact hv.symm ▸ k442_4
  · exact hv.symm ▸ k442_5
  · exact hv.symm ▸ k442_6
  · exact hv.symm ▸ k442_7
  · exact hv.symm ▸ k442_8
  · exact hv.symm ▸ k442_9
#print axioms close442
end AK3.Cost13.Batch
