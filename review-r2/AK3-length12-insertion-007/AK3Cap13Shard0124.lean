import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix124 : List Int := [1,-6,-6,1,-6,-1]
private def w124_0 : List Int := [6,-1,-6,-6,1,1,1,-6,-6,1,-6,-1]
private theorem k124_0 : ClosedSkeleton12 w124_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_1 : List Int := [6,-1,6,6,1,1,1,-6,-6,1,-6,-1]
private theorem k124_1 : ClosedSkeleton12 w124_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_2 : List Int := [-1,6,6,1,-6,1,1,-6,-6,1,-6,-1]
private theorem k124_2 : ClosedSkeleton12 w124_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_3 : List Int := [-6,-6,-6,-6,-6,1,1,-6,-6,1,-6,-1]
private theorem k124_3 : ClosedSkeleton12 w124_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_4 : List Int := [-6,1,-6,-1,-1,6,1,-6,-6,1,-6,-1]
private theorem k124_4 : ClosedSkeleton12 w124_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_5 : List Int := [6,6,1,-6,1,6,1,-6,-6,1,-6,-1]
private theorem k124_5 : ClosedSkeleton12 w124_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_6 : List Int := [-1,-1,6,1,6,6,1,-6,-6,1,-6,-1]
private theorem k124_6 : ClosedSkeleton12 w124_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket124 : List (List Int) := [w124_0,w124_1,w124_2,w124_3,w124_4,w124_5,w124_6]
private theorem cov124 : dfaShardWords suffix124 6 = bucket124 := by decide +kernel
theorem close124 (v : List Int) (hv : v ∈ dfaShardWords suffix124 6) : ClosedSkeleton12 v := by
  rw [cov124] at hv
  simp only [bucket124,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k124_0
  · exact hv.symm ▸ k124_1
  · exact hv.symm ▸ k124_2
  · exact hv.symm ▸ k124_3
  · exact hv.symm ▸ k124_4
  · exact hv.symm ▸ k124_5
  · exact hv.symm ▸ k124_6
#print axioms close124
end AK3.Cost13.Batch
