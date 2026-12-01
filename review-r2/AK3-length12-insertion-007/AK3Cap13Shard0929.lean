import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix929 : List Int := [6,-1,-6,1,6,6]
private def w929_0 : List Int := [6,6,-1,-6,-6,-1,6,-1,-6,1,6,6]
private theorem k929_0 : ClosedSkeleton12 w929_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_1 : List Int := [-6,1,1,6,1,1,6,-1,-6,1,6,6]
private theorem k929_1 : ClosedSkeleton12 w929_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_2 : List Int := [6,-1,-6,1,-6,1,6,-1,-6,1,6,6]
private theorem k929_2 : ClosedSkeleton12 w929_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_3 : List Int := [6,-1,6,1,-6,1,6,-1,-6,1,6,6]
private theorem k929_3 : ClosedSkeleton12 w929_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_4 : List Int := [-1,-6,-1,-1,6,1,6,-1,-6,1,6,6]
private theorem k929_4 : ClosedSkeleton12 w929_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_5 : List Int := [-1,-1,-6,-1,-1,6,6,-1,-6,1,6,6]
private theorem k929_5 : ClosedSkeleton12 w929_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_6 : List Int := [-1,-1,-6,1,1,6,6,-1,-6,1,6,6]
private theorem k929_6 : ClosedSkeleton12 w929_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket929 : List (List Int) := [w929_0,w929_1,w929_2,w929_3,w929_4,w929_5,w929_6]
private theorem cov929 : dfaShardWords suffix929 6 = bucket929 := by decide +kernel
theorem close929 (v : List Int) (hv : v ∈ dfaShardWords suffix929 6) : ClosedSkeleton12 v := by
  rw [cov929] at hv
  simp only [bucket929,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k929_0
  · exact hv.symm ▸ k929_1
  · exact hv.symm ▸ k929_2
  · exact hv.symm ▸ k929_3
  · exact hv.symm ▸ k929_4
  · exact hv.symm ▸ k929_5
  · exact hv.symm ▸ k929_6
#print axioms close929
end AK3.Cost13.Batch
