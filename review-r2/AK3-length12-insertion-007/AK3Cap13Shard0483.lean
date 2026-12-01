import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix483 : List Int := [-1,6,6,6,6,1]
private def w483_0 : List Int := [1,-6,-1,-1,-1,-1,-1,6,6,6,6,1]
private theorem k483_0 : ClosedSkeleton12 w483_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_1 : List Int := [-6,-6,-6,1,-6,-1,-1,6,6,6,6,1]
private theorem k483_1 : ClosedSkeleton12 w483_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_2 : List Int := [6,6,6,1,-6,-1,-1,6,6,6,6,1]
private theorem k483_2 : ClosedSkeleton12 w483_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,6,6,6,6,1]
private theorem k483_3 : ClosedSkeleton12 w483_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_4 : List Int := [-6,1,1,6,-1,-6,-1,6,6,6,6,1]
private theorem k483_4 : ClosedSkeleton12 w483_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_5 : List Int := [6,1,6,-1,-6,-6,-1,6,6,6,6,1]
private theorem k483_5 : ClosedSkeleton12 w483_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_6 : List Int := [6,-1,-1,6,-1,6,-1,6,6,6,6,1]
private theorem k483_6 : ClosedSkeleton12 w483_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_7 : List Int := [-6,-1,6,-1,6,6,-1,6,6,6,6,1]
private theorem k483_7 : ClosedSkeleton12 w483_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_8 : List Int := [1,6,6,6,6,6,-1,6,6,6,6,1]
private theorem k483_8 : ClosedSkeleton12 w483_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket483 : List (List Int) := [w483_0,w483_1,w483_2,w483_3,w483_4,w483_5,w483_6,w483_7,w483_8]
private theorem cov483 : dfaShardWords suffix483 6 = bucket483 := by decide +kernel
theorem close483 (v : List Int) (hv : v ∈ dfaShardWords suffix483 6) : ClosedSkeleton12 v := by
  rw [cov483] at hv
  simp only [bucket483,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k483_0
  · exact hv.symm ▸ k483_1
  · exact hv.symm ▸ k483_2
  · exact hv.symm ▸ k483_3
  · exact hv.symm ▸ k483_4
  · exact hv.symm ▸ k483_5
  · exact hv.symm ▸ k483_6
  · exact hv.symm ▸ k483_7
  · exact hv.symm ▸ k483_8
#print axioms close483
end AK3.Cost13.Batch
