import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix56 : List Int := [6,-1,-1,6,-1,-1]
private def w56_0 : List Int := [-6,-6,1,6,1,1,6,-1,-1,6,-1,-1]
private theorem k56_0 : ClosedSkeleton12 w56_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_1 : List Int := [-1,6,-1,-6,-6,1,6,-1,-1,6,-1,-1]
private theorem k56_1 : ClosedSkeleton12 w56_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_2 : List Int := [1,1,6,-1,6,1,6,-1,-1,6,-1,-1]
private theorem k56_2 : ClosedSkeleton12 w56_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_3 : List Int := [-1,-1,-1,-1,-1,6,6,-1,-1,6,-1,-1]
private theorem k56_3 : ClosedSkeleton12 w56_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_4 : List Int := [-6,1,1,6,-1,6,6,-1,-1,6,-1,-1]
private theorem k56_4 : ClosedSkeleton12 w56_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_5 : List Int := [1,-6,-1,-1,6,6,6,-1,-1,6,-1,-1]
private theorem k56_5 : ClosedSkeleton12 w56_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_6 : List Int := [1,-6,1,1,6,6,6,-1,-1,6,-1,-1]
private theorem k56_6 : ClosedSkeleton12 w56_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket56 : List (List Int) := [w56_0,w56_1,w56_2,w56_3,w56_4,w56_5,w56_6]
private theorem cov56 : dfaShardWords suffix56 6 = bucket56 := by decide +kernel
theorem close56 (v : List Int) (hv : v ∈ dfaShardWords suffix56 6) : ClosedSkeleton12 v := by
  rw [cov56] at hv
  simp only [bucket56,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k56_0
  · exact hv.symm ▸ k56_1
  · exact hv.symm ▸ k56_2
  · exact hv.symm ▸ k56_3
  · exact hv.symm ▸ k56_4
  · exact hv.symm ▸ k56_5
  · exact hv.symm ▸ k56_6
#print axioms close56
end AK3.Cost13.Batch
