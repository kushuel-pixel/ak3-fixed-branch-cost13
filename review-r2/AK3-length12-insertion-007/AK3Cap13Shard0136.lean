import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix136 : List Int := [-6,-1,-1,-6,-6,-1]
private def w136_0 : List Int := [1,-6,-1,6,-1,-1,-6,-1,-1,-6,-6,-1]
private theorem k136_0 : ClosedSkeleton12 w136_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_1 : List Int := [1,-6,1,6,-1,-1,-6,-1,-1,-6,-6,-1]
private theorem k136_1 : ClosedSkeleton12 w136_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_2 : List Int := [-1,6,6,1,6,-1,-6,-1,-1,-6,-6,-1]
private theorem k136_2 : ClosedSkeleton12 w136_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_3 : List Int := [-1,-6,1,6,1,1,-6,-1,-1,-6,-6,-1]
private theorem k136_3 : ClosedSkeleton12 w136_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_4 : ClosedSkeleton12 w136_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_5 : List Int := [1,6,6,-1,6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_5 : ClosedSkeleton12 w136_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_6 : List Int := [1,6,6,1,6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_6 : ClosedSkeleton12 w136_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_7 : List Int := [-1,-1,6,6,6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_7 : ClosedSkeleton12 w136_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-1,-1,-6,-6,-1]
private theorem k136_8 : ClosedSkeleton12 w136_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_9 : List Int := [-1,6,1,1,1,-6,-6,-1,-1,-6,-6,-1]
private theorem k136_9 : ClosedSkeleton12 w136_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket136 : List (List Int) := [w136_0,w136_1,w136_2,w136_3,w136_4,w136_5,w136_6,w136_7,w136_8,w136_9]
private theorem cov136 : dfaShardWords suffix136 6 = bucket136 := by decide +kernel
theorem close136 (v : List Int) (hv : v ∈ dfaShardWords suffix136 6) : ClosedSkeleton12 v := by
  rw [cov136] at hv
  simp only [bucket136,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k136_0
  · exact hv.symm ▸ k136_1
  · exact hv.symm ▸ k136_2
  · exact hv.symm ▸ k136_3
  · exact hv.symm ▸ k136_4
  · exact hv.symm ▸ k136_5
  · exact hv.symm ▸ k136_6
  · exact hv.symm ▸ k136_7
  · exact hv.symm ▸ k136_8
  · exact hv.symm ▸ k136_9
#print axioms close136
end AK3.Cost13.Batch
