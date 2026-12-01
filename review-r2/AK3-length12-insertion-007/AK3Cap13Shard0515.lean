import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix515 : List Int := [6,-1,-1,-6,-1,-6]
private def w515_0 : List Int := [6,-1,-6,1,-6,-1,6,-1,-1,-6,-1,-6]
private theorem k515_0 : ClosedSkeleton12 w515_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_1 : List Int := [6,-1,6,1,-6,-1,6,-1,-1,-6,-1,-6]
private theorem k515_1 : ClosedSkeleton12 w515_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_2 : List Int := [-1,-6,-1,-1,6,-1,6,-1,-1,-6,-1,-6]
private theorem k515_2 : ClosedSkeleton12 w515_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_3 : List Int := [6,1,6,-1,-6,1,6,-1,-1,-6,-1,-6]
private theorem k515_3 : ClosedSkeleton12 w515_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_4 : List Int := [1,-6,-1,-1,6,1,6,-1,-1,-6,-1,-6]
private theorem k515_4 : ClosedSkeleton12 w515_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_5 : List Int := [1,-6,1,1,6,1,6,-1,-1,-6,-1,-6]
private theorem k515_5 : ClosedSkeleton12 w515_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_6 : List Int := [-6,-1,-1,-1,-1,6,6,-1,-1,-6,-1,-6]
private theorem k515_6 : ClosedSkeleton12 w515_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket515 : List (List Int) := [w515_0,w515_1,w515_2,w515_3,w515_4,w515_5,w515_6]
private theorem cov515 : dfaShardWords suffix515 6 = bucket515 := by decide +kernel
theorem close515 (v : List Int) (hv : v ∈ dfaShardWords suffix515 6) : ClosedSkeleton12 v := by
  rw [cov515] at hv
  simp only [bucket515,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k515_0
  · exact hv.symm ▸ k515_1
  · exact hv.symm ▸ k515_2
  · exact hv.symm ▸ k515_3
  · exact hv.symm ▸ k515_4
  · exact hv.symm ▸ k515_5
  · exact hv.symm ▸ k515_6
#print axioms close515
end AK3.Cost13.Batch
