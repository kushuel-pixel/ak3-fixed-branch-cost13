import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix706 : List Int := [1,-6,-1,-6,-6,-6]
private def w706_0 : List Int := [6,1,1,1,1,1,1,-6,-1,-6,-6,-6]
private theorem k706_0 : ClosedSkeleton12 w706_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_1 : List Int := [-1,-6,1,-6,1,1,1,-6,-1,-6,-6,-6]
private theorem k706_1 : ClosedSkeleton12 w706_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_2 : List Int := [1,-6,-6,1,-6,1,1,-6,-1,-6,-6,-6]
private theorem k706_2 : ClosedSkeleton12 w706_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_3 : List Int := [-1,-1,-1,6,-1,-6,1,-6,-1,-6,-6,-6]
private theorem k706_3 : ClosedSkeleton12 w706_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_4 : List Int := [1,1,1,6,-1,-6,1,-6,-1,-6,-6,-6]
private theorem k706_4 : ClosedSkeleton12 w706_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_5 : List Int := [6,-1,-6,-6,-6,-6,1,-6,-1,-6,-6,-6]
private theorem k706_5 : ClosedSkeleton12 w706_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_6 : List Int := [-1,-1,-1,6,-1,6,1,-6,-1,-6,-6,-6]
private theorem k706_6 : ClosedSkeleton12 w706_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_7 : List Int := [1,1,1,6,-1,6,1,-6,-1,-6,-6,-6]
private theorem k706_7 : ClosedSkeleton12 w706_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_8 : List Int := [6,-1,6,6,6,6,1,-6,-1,-6,-6,-6]
private theorem k706_8 : ClosedSkeleton12 w706_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket706 : List (List Int) := [w706_0,w706_1,w706_2,w706_3,w706_4,w706_5,w706_6,w706_7,w706_8]
private theorem cov706 : dfaShardWords suffix706 6 = bucket706 := by decide +kernel
theorem close706 (v : List Int) (hv : v ∈ dfaShardWords suffix706 6) : ClosedSkeleton12 v := by
  rw [cov706] at hv
  simp only [bucket706,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k706_0
  · exact hv.symm ▸ k706_1
  · exact hv.symm ▸ k706_2
  · exact hv.symm ▸ k706_3
  · exact hv.symm ▸ k706_4
  · exact hv.symm ▸ k706_5
  · exact hv.symm ▸ k706_6
  · exact hv.symm ▸ k706_7
  · exact hv.symm ▸ k706_8
#print axioms close706
end AK3.Cost13.Batch
