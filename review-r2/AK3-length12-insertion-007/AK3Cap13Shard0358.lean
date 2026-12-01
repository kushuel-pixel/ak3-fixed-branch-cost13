import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix358 : List Int := [1,6,1,1,-6,1]
private def w358_0 : List Int := [6,-1,-6,-6,-6,1,1,6,1,1,-6,1]
private theorem k358_0 : ClosedSkeleton12 w358_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_1 : List Int := [6,-1,6,6,6,1,1,6,1,1,-6,1]
private theorem k358_1 : ClosedSkeleton12 w358_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_2 : List Int := [6,6,-1,-1,-1,-6,1,6,1,1,-6,1]
private theorem k358_2 : ClosedSkeleton12 w358_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_3 : List Int := [-1,6,6,-1,-1,-6,1,6,1,1,-6,1]
private theorem k358_3 : ClosedSkeleton12 w358_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_4 : List Int := [6,6,1,1,1,-6,1,6,1,1,-6,1]
private theorem k358_4 : ClosedSkeleton12 w358_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_5 : List Int := [1,1,6,6,1,-6,1,6,1,1,-6,1]
private theorem k358_5 : ClosedSkeleton12 w358_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_6 : List Int := [-6,-1,6,1,-6,-6,1,6,1,1,-6,1]
private theorem k358_6 : ClosedSkeleton12 w358_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_7 : List Int := [-6,1,1,6,1,6,1,6,1,1,-6,1]
private theorem k358_7 : ClosedSkeleton12 w358_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_8 : List Int := [-1,-6,-1,-1,6,6,1,6,1,1,-6,1]
private theorem k358_8 : ClosedSkeleton12 w358_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket358 : List (List Int) := [w358_0,w358_1,w358_2,w358_3,w358_4,w358_5,w358_6,w358_7,w358_8]
private theorem cov358 : dfaShardWords suffix358 6 = bucket358 := by decide +kernel
theorem close358 (v : List Int) (hv : v ∈ dfaShardWords suffix358 6) : ClosedSkeleton12 v := by
  rw [cov358] at hv
  simp only [bucket358,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k358_0
  · exact hv.symm ▸ k358_1
  · exact hv.symm ▸ k358_2
  · exact hv.symm ▸ k358_3
  · exact hv.symm ▸ k358_4
  · exact hv.symm ▸ k358_5
  · exact hv.symm ▸ k358_6
  · exact hv.symm ▸ k358_7
  · exact hv.symm ▸ k358_8
#print axioms close358
end AK3.Cost13.Batch
