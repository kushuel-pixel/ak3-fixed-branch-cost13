import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix899 : List Int := [6,6,-1,-1,6,6]
private def w899_0 : List Int := [1,6,-1,-1,-1,-1,6,6,-1,-1,6,6]
private theorem k899_0 : ClosedSkeleton12 w899_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_1 : List Int := [-6,-6,1,6,-1,-1,6,6,-1,-1,6,6]
private theorem k899_1 : ClosedSkeleton12 w899_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_2 : List Int := [-1,-1,-6,-1,-6,-1,6,6,-1,-1,6,6]
private theorem k899_2 : ClosedSkeleton12 w899_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_3 : List Int := [-1,-1,-6,1,-6,-1,6,6,-1,-1,6,6]
private theorem k899_3 : ClosedSkeleton12 w899_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_4 : List Int := [-6,-6,-6,1,6,-1,6,6,-1,-1,6,6]
private theorem k899_4 : ClosedSkeleton12 w899_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_5 : List Int := [6,6,6,1,6,-1,6,6,-1,-1,6,6]
private theorem k899_5 : ClosedSkeleton12 w899_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_6 : List Int := [1,-6,-1,6,6,-1,6,6,-1,-1,6,6]
private theorem k899_6 : ClosedSkeleton12 w899_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_7 : List Int := [1,-6,1,6,6,-1,6,6,-1,-1,6,6]
private theorem k899_7 : ClosedSkeleton12 w899_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_8 : List Int := [-6,1,1,-6,-1,6,6,6,-1,-1,6,6]
private theorem k899_8 : ClosedSkeleton12 w899_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_9 : List Int := [1,1,-6,-6,-1,6,6,6,-1,-1,6,6]
private theorem k899_9 : ClosedSkeleton12 w899_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_10 : List Int := [-1,-6,-6,1,1,6,6,6,-1,-1,6,6]
private theorem k899_10 : ClosedSkeleton12 w899_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_11 : List Int := [-6,1,-6,-1,6,6,6,6,-1,-1,6,6]
private theorem k899_11 : ClosedSkeleton12 w899_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_12 : List Int := [6,1,-6,1,6,6,6,6,-1,-1,6,6]
private theorem k899_12 : ClosedSkeleton12 w899_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket899 : List (List Int) := [w899_0,w899_1,w899_2,w899_3,w899_4,w899_5,w899_6,w899_7,w899_8,w899_9,w899_10,w899_11,w899_12]
private theorem cov899 : dfaShardWords suffix899 6 = bucket899 := by decide +kernel
theorem close899 (v : List Int) (hv : v ∈ dfaShardWords suffix899 6) : ClosedSkeleton12 v := by
  rw [cov899] at hv
  simp only [bucket899,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k899_0
  · exact hv.symm ▸ k899_1
  · exact hv.symm ▸ k899_2
  · exact hv.symm ▸ k899_3
  · exact hv.symm ▸ k899_4
  · exact hv.symm ▸ k899_5
  · exact hv.symm ▸ k899_6
  · exact hv.symm ▸ k899_7
  · exact hv.symm ▸ k899_8
  · exact hv.symm ▸ k899_9
  · exact hv.symm ▸ k899_10
  · exact hv.symm ▸ k899_11
  · exact hv.symm ▸ k899_12
#print axioms close899
end AK3.Cost13.Batch
