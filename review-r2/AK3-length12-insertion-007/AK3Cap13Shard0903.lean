import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix903 : List Int := [1,1,-6,-1,6,6]
private def w903_0 : List Int := [-6,-1,6,6,1,1,1,1,-6,-1,6,6]
private theorem k903_0 : ClosedSkeleton12 w903_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_1 : List Int := [-1,-6,-6,1,-6,1,1,1,-6,-1,6,6]
private theorem k903_1 : ClosedSkeleton12 w903_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_2 : List Int := [-1,-6,-6,1,6,1,1,1,-6,-1,6,6]
private theorem k903_2 : ClosedSkeleton12 w903_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_3 : List Int := [6,1,6,-1,-1,-6,1,1,-6,-1,6,6]
private theorem k903_3 : ClosedSkeleton12 w903_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_4 : List Int := [-6,-6,1,6,1,-6,1,1,-6,-1,6,6]
private theorem k903_4 : ClosedSkeleton12 w903_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_5 : List Int := [-1,6,-1,-6,-6,-6,1,1,-6,-1,6,6]
private theorem k903_5 : ClosedSkeleton12 w903_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_6 : List Int := [6,1,-6,-1,-1,6,1,1,-6,-1,6,6]
private theorem k903_6 : ClosedSkeleton12 w903_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_7 : List Int := [6,6,1,-6,-1,6,1,1,-6,-1,6,6]
private theorem k903_7 : ClosedSkeleton12 w903_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_8 : List Int := [-6,1,-6,1,1,6,1,1,-6,-1,6,6]
private theorem k903_8 : ClosedSkeleton12 w903_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_9 : List Int := [-6,-6,1,-6,1,6,1,1,-6,-1,6,6]
private theorem k903_9 : ClosedSkeleton12 w903_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_10 : List Int := [-1,-1,6,-1,6,6,1,1,-6,-1,6,6]
private theorem k903_10 : ClosedSkeleton12 w903_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_11 : List Int := [-1,6,-1,6,6,6,1,1,-6,-1,6,6]
private theorem k903_11 : ClosedSkeleton12 w903_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket903 : List (List Int) := [w903_0,w903_1,w903_2,w903_3,w903_4,w903_5,w903_6,w903_7,w903_8,w903_9,w903_10,w903_11]
private theorem cov903 : dfaShardWords suffix903 6 = bucket903 := by decide +kernel
theorem close903 (v : List Int) (hv : v ∈ dfaShardWords suffix903 6) : ClosedSkeleton12 v := by
  rw [cov903] at hv
  simp only [bucket903,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k903_0
  · exact hv.symm ▸ k903_1
  · exact hv.symm ▸ k903_2
  · exact hv.symm ▸ k903_3
  · exact hv.symm ▸ k903_4
  · exact hv.symm ▸ k903_5
  · exact hv.symm ▸ k903_6
  · exact hv.symm ▸ k903_7
  · exact hv.symm ▸ k903_8
  · exact hv.symm ▸ k903_9
  · exact hv.symm ▸ k903_10
  · exact hv.symm ▸ k903_11
#print axioms close903
end AK3.Cost13.Batch
