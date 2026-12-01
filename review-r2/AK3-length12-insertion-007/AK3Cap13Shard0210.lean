import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix210 : List Int := [1,1,6,1,6,-1]
private def w210_0 : List Int := [6,6,-1,6,6,1,1,1,6,1,6,-1]
private theorem k210_0 : ClosedSkeleton12 w210_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_1 : List Int := [-1,6,6,6,6,1,1,1,6,1,6,-1]
private theorem k210_1 : ClosedSkeleton12 w210_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_2 : List Int := [1,1,6,-1,-1,-6,1,1,6,1,6,-1]
private theorem k210_2 : ClosedSkeleton12 w210_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_3 : List Int := [1,6,-1,-6,-1,-6,1,1,6,1,6,-1]
private theorem k210_3 : ClosedSkeleton12 w210_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_4 : List Int := [-6,-1,6,6,1,-6,1,1,6,1,6,-1]
private theorem k210_4 : ClosedSkeleton12 w210_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_5 : List Int := [-1,-6,-6,1,-6,-6,1,1,6,1,6,-1]
private theorem k210_5 : ClosedSkeleton12 w210_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_6 : List Int := [1,1,6,-1,-1,6,1,1,6,1,6,-1]
private theorem k210_6 : ClosedSkeleton12 w210_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_7 : List Int := [1,6,-1,-6,-1,6,1,1,6,1,6,-1]
private theorem k210_7 : ClosedSkeleton12 w210_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_8 : List Int := [-6,-1,6,6,1,6,1,1,6,1,6,-1]
private theorem k210_8 : ClosedSkeleton12 w210_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_9 : List Int := [-1,-6,-6,1,6,6,1,1,6,1,6,-1]
private theorem k210_9 : ClosedSkeleton12 w210_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket210 : List (List Int) := [w210_0,w210_1,w210_2,w210_3,w210_4,w210_5,w210_6,w210_7,w210_8,w210_9]
private theorem cov210 : dfaShardWords suffix210 6 = bucket210 := by decide +kernel
theorem close210 (v : List Int) (hv : v ∈ dfaShardWords suffix210 6) : ClosedSkeleton12 v := by
  rw [cov210] at hv
  simp only [bucket210,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k210_0
  · exact hv.symm ▸ k210_1
  · exact hv.symm ▸ k210_2
  · exact hv.symm ▸ k210_3
  · exact hv.symm ▸ k210_4
  · exact hv.symm ▸ k210_5
  · exact hv.symm ▸ k210_6
  · exact hv.symm ▸ k210_7
  · exact hv.symm ▸ k210_8
  · exact hv.symm ▸ k210_9
#print axioms close210
end AK3.Cost13.Batch
