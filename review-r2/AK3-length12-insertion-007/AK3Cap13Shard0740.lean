import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix740 : List Int := [6,-1,-6,-1,-1,6]
private def w740_0 : List Int := [-6,-1,-1,-1,-1,-1,6,-1,-6,-1,-1,6]
private theorem k740_0 : ClosedSkeleton12 w740_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_1 : List Int := [-1,-1,-1,-1,-6,-1,6,-1,-6,-1,-1,6]
private theorem k740_1 : ClosedSkeleton12 w740_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_2 : List Int := [6,6,6,6,6,1,6,-1,-6,-1,-1,6]
private theorem k740_2 : ClosedSkeleton12 w740_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_3 : List Int := [-6,-6,1,-6,-1,6,6,-1,-6,-1,-1,6]
private theorem k740_3 : ClosedSkeleton12 w740_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_4 : List Int := [6,1,-6,1,1,6,6,-1,-6,-1,-1,6]
private theorem k740_4 : ClosedSkeleton12 w740_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_5 : List Int := [-1,-6,-1,6,6,6,6,-1,-6,-1,-1,6]
private theorem k740_5 : ClosedSkeleton12 w740_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket740 : List (List Int) := [w740_0,w740_1,w740_2,w740_3,w740_4,w740_5]
private theorem cov740 : dfaShardWords suffix740 6 = bucket740 := by decide +kernel
theorem close740 (v : List Int) (hv : v ∈ dfaShardWords suffix740 6) : ClosedSkeleton12 v := by
  rw [cov740] at hv
  simp only [bucket740,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k740_0
  · exact hv.symm ▸ k740_1
  · exact hv.symm ▸ k740_2
  · exact hv.symm ▸ k740_3
  · exact hv.symm ▸ k740_4
  · exact hv.symm ▸ k740_5
#print axioms close740
end AK3.Cost13.Batch
