import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix597 : List Int := [-1,-6,-1,-6,1,-6]
private def w597_0 : List Int := [1,-6,-1,-1,-1,-1,-1,-6,-1,-6,1,-6]
private theorem k597_0 : ClosedSkeleton12 w597_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_1 : List Int := [-6,-6,-6,1,-6,-1,-1,-6,-1,-6,1,-6]
private theorem k597_1 : ClosedSkeleton12 w597_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_2 : List Int := [6,6,6,1,-6,-1,-1,-6,-1,-6,1,-6]
private theorem k597_2 : ClosedSkeleton12 w597_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,-6,-1,-6,1,-6]
private theorem k597_3 : ClosedSkeleton12 w597_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_4 : List Int := [-6,1,1,6,-1,-6,-1,-6,-1,-6,1,-6]
private theorem k597_4 : ClosedSkeleton12 w597_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_5 : List Int := [6,1,6,-1,-6,-6,-1,-6,-1,-6,1,-6]
private theorem k597_5 : ClosedSkeleton12 w597_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_6 : List Int := [6,-1,-1,6,-1,6,-1,-6,-1,-6,1,-6]
private theorem k597_6 : ClosedSkeleton12 w597_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_7 : List Int := [-6,-1,6,-1,6,6,-1,-6,-1,-6,1,-6]
private theorem k597_7 : ClosedSkeleton12 w597_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_8 : List Int := [1,6,6,6,6,6,-1,-6,-1,-6,1,-6]
private theorem k597_8 : ClosedSkeleton12 w597_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket597 : List (List Int) := [w597_0,w597_1,w597_2,w597_3,w597_4,w597_5,w597_6,w597_7,w597_8]
private theorem cov597 : dfaShardWords suffix597 6 = bucket597 := by decide +kernel
theorem close597 (v : List Int) (hv : v ∈ dfaShardWords suffix597 6) : ClosedSkeleton12 v := by
  rw [cov597] at hv
  simp only [bucket597,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k597_0
  · exact hv.symm ▸ k597_1
  · exact hv.symm ▸ k597_2
  · exact hv.symm ▸ k597_3
  · exact hv.symm ▸ k597_4
  · exact hv.symm ▸ k597_5
  · exact hv.symm ▸ k597_6
  · exact hv.symm ▸ k597_7
  · exact hv.symm ▸ k597_8
#print axioms close597
end AK3.Cost13.Batch
