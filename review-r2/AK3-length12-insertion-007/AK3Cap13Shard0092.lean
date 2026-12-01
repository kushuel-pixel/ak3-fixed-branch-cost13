import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix92 : List Int := [6,-1,-6,-1,-6,-1]
private def w92_0 : List Int := [-1,6,-1,-1,-1,-1,6,-1,-6,-1,-6,-1]
private theorem k92_0 : ClosedSkeleton12 w92_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_1 : List Int := [-6,-6,-6,-1,6,-1,6,-1,-6,-1,-6,-1]
private theorem k92_1 : ClosedSkeleton12 w92_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_2 : List Int := [6,6,6,-1,6,-1,6,-1,-6,-1,-6,-1]
private theorem k92_2 : ClosedSkeleton12 w92_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_3 : List Int := [6,6,-1,-6,1,1,6,-1,-6,-1,-6,-1]
private theorem k92_3 : ClosedSkeleton12 w92_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_4 : List Int := [1,1,6,1,-6,1,6,-1,-6,-1,-6,-1]
private theorem k92_4 : ClosedSkeleton12 w92_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_5 : List Int := [-1,6,1,-6,-6,1,6,-1,-6,-1,-6,-1]
private theorem k92_5 : ClosedSkeleton12 w92_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_6 : List Int := [1,1,6,1,6,1,6,-1,-6,-1,-6,-1]
private theorem k92_6 : ClosedSkeleton12 w92_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_7 : List Int := [-1,6,1,6,6,1,6,-1,-6,-1,-6,-1]
private theorem k92_7 : ClosedSkeleton12 w92_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_8 : List Int := [-6,-1,-1,-6,-1,6,6,-1,-6,-1,-6,-1]
private theorem k92_8 : ClosedSkeleton12 w92_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_9 : List Int := [6,-1,-1,-6,1,6,6,-1,-6,-1,-6,-1]
private theorem k92_9 : ClosedSkeleton12 w92_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_10 : List Int := [1,6,1,1,6,6,6,-1,-6,-1,-6,-1]
private theorem k92_10 : ClosedSkeleton12 w92_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_11 : List Int := [6,1,6,1,6,6,6,-1,-6,-1,-6,-1]
private theorem k92_11 : ClosedSkeleton12 w92_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket92 : List (List Int) := [w92_0,w92_1,w92_2,w92_3,w92_4,w92_5,w92_6,w92_7,w92_8,w92_9,w92_10,w92_11]
private theorem cov92 : dfaShardWords suffix92 6 = bucket92 := by decide +kernel
theorem close92 (v : List Int) (hv : v ∈ dfaShardWords suffix92 6) : ClosedSkeleton12 v := by
  rw [cov92] at hv
  simp only [bucket92,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k92_0
  · exact hv.symm ▸ k92_1
  · exact hv.symm ▸ k92_2
  · exact hv.symm ▸ k92_3
  · exact hv.symm ▸ k92_4
  · exact hv.symm ▸ k92_5
  · exact hv.symm ▸ k92_6
  · exact hv.symm ▸ k92_7
  · exact hv.symm ▸ k92_8
  · exact hv.symm ▸ k92_9
  · exact hv.symm ▸ k92_10
  · exact hv.symm ▸ k92_11
#print axioms close92
end AK3.Cost13.Batch
