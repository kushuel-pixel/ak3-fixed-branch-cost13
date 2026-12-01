import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix198 : List Int := [-1,-1,-6,1,6,-1]
private def w198_0 : List Int := [6,6,-1,-6,-6,-1,-1,-1,-6,1,6,-1]
private theorem k198_0 : ClosedSkeleton12 w198_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_1 : List Int := [6,1,-6,-6,-1,-6,-1,-1,-6,1,6,-1]
private theorem k198_1 : ClosedSkeleton12 w198_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_2 : List Int := [-1,6,-1,6,1,-6,-1,-1,-6,1,6,-1]
private theorem k198_2 : ClosedSkeleton12 w198_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_3 : List Int := [1,6,6,-1,-6,-6,-1,-1,-6,1,6,-1]
private theorem k198_3 : ClosedSkeleton12 w198_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_4 : List Int := [1,6,6,1,-6,-6,-1,-1,-6,1,6,-1]
private theorem k198_4 : ClosedSkeleton12 w198_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_5 : List Int := [-1,-1,-6,-1,-1,6,-1,-1,-6,1,6,-1]
private theorem k198_5 : ClosedSkeleton12 w198_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_6 : List Int := [-1,-1,-6,1,1,6,-1,-1,-6,1,6,-1]
private theorem k198_6 : ClosedSkeleton12 w198_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket198 : List (List Int) := [w198_0,w198_1,w198_2,w198_3,w198_4,w198_5,w198_6]
private theorem cov198 : dfaShardWords suffix198 6 = bucket198 := by decide +kernel
theorem close198 (v : List Int) (hv : v ∈ dfaShardWords suffix198 6) : ClosedSkeleton12 v := by
  rw [cov198] at hv
  simp only [bucket198,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k198_0
  · exact hv.symm ▸ k198_1
  · exact hv.symm ▸ k198_2
  · exact hv.symm ▸ k198_3
  · exact hv.symm ▸ k198_4
  · exact hv.symm ▸ k198_5
  · exact hv.symm ▸ k198_6
#print axioms close198
end AK3.Cost13.Batch
