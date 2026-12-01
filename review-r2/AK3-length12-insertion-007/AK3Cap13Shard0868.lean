import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix868 : List Int := [1,-6,-1,6,1,6]
private def w868_0 : List Int := [6,-1,-6,-6,-6,1,1,-6,-1,6,1,6]
private theorem k868_0 : ClosedSkeleton12 w868_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_1 : List Int := [6,-1,6,6,6,1,1,-6,-1,6,1,6]
private theorem k868_1 : ClosedSkeleton12 w868_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_2 : List Int := [6,6,-1,-1,-1,-6,1,-6,-1,6,1,6]
private theorem k868_2 : ClosedSkeleton12 w868_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_3 : List Int := [-1,6,6,-1,-1,-6,1,-6,-1,6,1,6]
private theorem k868_3 : ClosedSkeleton12 w868_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_4 : List Int := [6,6,1,1,1,-6,1,-6,-1,6,1,6]
private theorem k868_4 : ClosedSkeleton12 w868_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_5 : List Int := [1,1,6,6,1,-6,1,-6,-1,6,1,6]
private theorem k868_5 : ClosedSkeleton12 w868_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_6 : List Int := [-6,-1,6,1,-6,-6,1,-6,-1,6,1,6]
private theorem k868_6 : ClosedSkeleton12 w868_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_7 : List Int := [-6,1,1,6,1,6,1,-6,-1,6,1,6]
private theorem k868_7 : ClosedSkeleton12 w868_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_8 : List Int := [-1,-6,-1,-1,6,6,1,-6,-1,6,1,6]
private theorem k868_8 : ClosedSkeleton12 w868_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket868 : List (List Int) := [w868_0,w868_1,w868_2,w868_3,w868_4,w868_5,w868_6,w868_7,w868_8]
private theorem cov868 : dfaShardWords suffix868 6 = bucket868 := by decide +kernel
theorem close868 (v : List Int) (hv : v ∈ dfaShardWords suffix868 6) : ClosedSkeleton12 v := by
  rw [cov868] at hv
  simp only [bucket868,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k868_0
  · exact hv.symm ▸ k868_1
  · exact hv.symm ▸ k868_2
  · exact hv.symm ▸ k868_3
  · exact hv.symm ▸ k868_4
  · exact hv.symm ▸ k868_5
  · exact hv.symm ▸ k868_6
  · exact hv.symm ▸ k868_7
  · exact hv.symm ▸ k868_8
#print axioms close868
end AK3.Cost13.Batch
