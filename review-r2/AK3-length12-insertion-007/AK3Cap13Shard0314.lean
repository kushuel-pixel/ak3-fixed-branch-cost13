import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix314 : List Int := [6,6,1,6,1,1]
private def w314_0 : List Int := [6,-1,-6,1,-6,-1,6,6,1,6,1,1]
private theorem k314_0 : ClosedSkeleton12 w314_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_1 : List Int := [6,-1,6,1,-6,-1,6,6,1,6,1,1]
private theorem k314_1 : ClosedSkeleton12 w314_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_2 : List Int := [-1,-6,-1,-1,6,-1,6,6,1,6,1,1]
private theorem k314_2 : ClosedSkeleton12 w314_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_3 : List Int := [6,1,6,-1,-6,1,6,6,1,6,1,1]
private theorem k314_3 : ClosedSkeleton12 w314_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_4 : List Int := [1,-6,-1,-1,6,1,6,6,1,6,1,1]
private theorem k314_4 : ClosedSkeleton12 w314_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_5 : List Int := [1,-6,1,1,6,1,6,6,1,6,1,1]
private theorem k314_5 : ClosedSkeleton12 w314_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_6 : List Int := [-6,-1,-1,-1,-1,6,6,6,1,6,1,1]
private theorem k314_6 : ClosedSkeleton12 w314_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket314 : List (List Int) := [w314_0,w314_1,w314_2,w314_3,w314_4,w314_5,w314_6]
private theorem cov314 : dfaShardWords suffix314 6 = bucket314 := by decide +kernel
theorem close314 (v : List Int) (hv : v ∈ dfaShardWords suffix314 6) : ClosedSkeleton12 v := by
  rw [cov314] at hv
  simp only [bucket314,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k314_0
  · exact hv.symm ▸ k314_1
  · exact hv.symm ▸ k314_2
  · exact hv.symm ▸ k314_3
  · exact hv.symm ▸ k314_4
  · exact hv.symm ▸ k314_5
  · exact hv.symm ▸ k314_6
#print axioms close314
end AK3.Cost13.Batch
