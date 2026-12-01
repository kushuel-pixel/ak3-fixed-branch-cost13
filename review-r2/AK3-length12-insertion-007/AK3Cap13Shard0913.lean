import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix913 : List Int := [-6,1,6,-1,6,6]
private def w913_0 : List Int := [6,6,-1,-1,-1,-1,-6,1,6,-1,6,6]
private theorem k913_0 : ClosedSkeleton12 w913_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_1 : List Int := [-1,6,6,-1,-1,-1,-6,1,6,-1,6,6]
private theorem k913_1 : ClosedSkeleton12 w913_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_2 : List Int := [-6,-1,6,1,-6,-1,-6,1,6,-1,6,6]
private theorem k913_2 : ClosedSkeleton12 w913_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_3 : List Int := [6,-1,-6,1,6,-1,-6,1,6,-1,6,6]
private theorem k913_3 : ClosedSkeleton12 w913_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_4 : List Int := [6,-1,6,1,6,-1,-6,1,6,-1,6,6]
private theorem k913_4 : ClosedSkeleton12 w913_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_5 : List Int := [-1,-1,-1,6,6,-1,-6,1,6,-1,6,6]
private theorem k913_5 : ClosedSkeleton12 w913_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_6 : List Int := [1,1,1,6,6,-1,-6,1,6,-1,6,6]
private theorem k913_6 : ClosedSkeleton12 w913_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_7 : List Int := [-1,6,6,1,1,1,-6,1,6,-1,6,6]
private theorem k913_7 : ClosedSkeleton12 w913_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_8 : List Int := [-6,-6,-6,-6,1,1,-6,1,6,-1,6,6]
private theorem k913_8 : ClosedSkeleton12 w913_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_9 : List Int := [-6,1,6,-1,-6,1,-6,1,6,-1,6,6]
private theorem k913_9 : ClosedSkeleton12 w913_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_10 : List Int := [-6,1,6,1,-6,1,-6,1,6,-1,6,6]
private theorem k913_10 : ClosedSkeleton12 w913_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_11 : List Int := [6,1,-6,-1,6,1,-6,1,6,-1,6,6]
private theorem k913_11 : ClosedSkeleton12 w913_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_12 : List Int := [-1,-6,1,6,-1,-6,-6,1,6,-1,6,6]
private theorem k913_12 : ClosedSkeleton12 w913_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_13 : List Int := [-6,-6,-6,1,1,-6,-6,1,6,-1,6,6]
private theorem k913_13 : ClosedSkeleton12 w913_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_14 : List Int := [6,6,6,1,1,-6,-6,1,6,-1,6,6]
private theorem k913_14 : ClosedSkeleton12 w913_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_15 : List Int := [1,-6,-1,6,1,-6,-6,1,6,-1,6,6]
private theorem k913_15 : ClosedSkeleton12 w913_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_16 : List Int := [1,-6,1,6,1,-6,-6,1,6,-1,6,6]
private theorem k913_16 : ClosedSkeleton12 w913_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_17 : List Int := [-6,1,1,-6,-6,-6,-6,1,6,-1,6,6]
private theorem k913_17 : ClosedSkeleton12 w913_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_18 : List Int := [1,1,-6,-6,-6,-6,-6,1,6,-1,6,6]
private theorem k913_18 : ClosedSkeleton12 w913_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket913 : List (List Int) := [w913_0,w913_1,w913_2,w913_3,w913_4,w913_5,w913_6,w913_7,w913_8,w913_9,w913_10,w913_11,w913_12,w913_13,w913_14,w913_15,w913_16,w913_17,w913_18]
private theorem cov913 : dfaShardWords suffix913 6 = bucket913 := by decide +kernel
theorem close913 (v : List Int) (hv : v ∈ dfaShardWords suffix913 6) : ClosedSkeleton12 v := by
  rw [cov913] at hv
  simp only [bucket913,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k913_0
  · exact hv.symm ▸ k913_1
  · exact hv.symm ▸ k913_2
  · exact hv.symm ▸ k913_3
  · exact hv.symm ▸ k913_4
  · exact hv.symm ▸ k913_5
  · exact hv.symm ▸ k913_6
  · exact hv.symm ▸ k913_7
  · exact hv.symm ▸ k913_8
  · exact hv.symm ▸ k913_9
  · exact hv.symm ▸ k913_10
  · exact hv.symm ▸ k913_11
  · exact hv.symm ▸ k913_12
  · exact hv.symm ▸ k913_13
  · exact hv.symm ▸ k913_14
  · exact hv.symm ▸ k913_15
  · exact hv.symm ▸ k913_16
  · exact hv.symm ▸ k913_17
  · exact hv.symm ▸ k913_18
#print axioms close913
end AK3.Cost13.Batch
