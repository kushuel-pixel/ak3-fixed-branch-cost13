import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix932 : List Int := [6,1,-6,1,6,6]
private def w932_0 : List Int := [6,6,6,6,-1,-1,6,1,-6,1,6,6]
private theorem k932_0 : ClosedSkeleton12 w932_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_1 : List Int := [-6,-6,-1,-6,-6,-1,6,1,-6,1,6,6]
private theorem k932_1 : ClosedSkeleton12 w932_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_2 : List Int := [-6,-6,-1,6,6,-1,6,1,-6,1,6,6]
private theorem k932_2 : ClosedSkeleton12 w932_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_3 : List Int := [-6,-6,1,1,1,1,6,1,-6,1,6,6]
private theorem k932_3 : ClosedSkeleton12 w932_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_4 : List Int := [6,1,1,-6,1,1,6,1,-6,1,6,6]
private theorem k932_4 : ClosedSkeleton12 w932_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_5 : List Int := [6,1,1,6,1,1,6,1,-6,1,6,6]
private theorem k932_5 : ClosedSkeleton12 w932_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_6 : List Int := [-1,-6,-1,-1,-6,1,6,1,-6,1,6,6]
private theorem k932_6 : ClosedSkeleton12 w932_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_7 : List Int := [-1,-1,-1,-6,-6,1,6,1,-6,1,6,6]
private theorem k932_7 : ClosedSkeleton12 w932_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_8 : List Int := [1,1,1,-6,-6,1,6,1,-6,1,6,6]
private theorem k932_8 : ClosedSkeleton12 w932_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_9 : List Int := [-6,-1,6,1,6,1,6,1,-6,1,6,6]
private theorem k932_9 : ClosedSkeleton12 w932_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_10 : List Int := [-1,6,-1,-6,-1,6,6,1,-6,1,6,6]
private theorem k932_10 : ClosedSkeleton12 w932_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_11 : List Int := [1,6,-1,6,-1,6,6,1,-6,1,6,6]
private theorem k932_11 : ClosedSkeleton12 w932_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_12 : List Int := [-1,-6,-1,-6,1,6,6,1,-6,1,6,6]
private theorem k932_12 : ClosedSkeleton12 w932_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_13 : List Int := [-6,1,6,6,1,6,6,1,-6,1,6,6]
private theorem k932_13 : ClosedSkeleton12 w932_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_14 : List Int := [1,-6,-6,1,6,6,6,1,-6,1,6,6]
private theorem k932_14 : ClosedSkeleton12 w932_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_15 : List Int := [6,-1,-1,6,6,6,6,1,-6,1,6,6]
private theorem k932_15 : ClosedSkeleton12 w932_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket932 : List (List Int) := [w932_0,w932_1,w932_2,w932_3,w932_4,w932_5,w932_6,w932_7,w932_8,w932_9,w932_10,w932_11,w932_12,w932_13,w932_14,w932_15]
private theorem cov932 : dfaShardWords suffix932 6 = bucket932 := by decide +kernel
theorem close932 (v : List Int) (hv : v ∈ dfaShardWords suffix932 6) : ClosedSkeleton12 v := by
  rw [cov932] at hv
  simp only [bucket932,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k932_0
  · exact hv.symm ▸ k932_1
  · exact hv.symm ▸ k932_2
  · exact hv.symm ▸ k932_3
  · exact hv.symm ▸ k932_4
  · exact hv.symm ▸ k932_5
  · exact hv.symm ▸ k932_6
  · exact hv.symm ▸ k932_7
  · exact hv.symm ▸ k932_8
  · exact hv.symm ▸ k932_9
  · exact hv.symm ▸ k932_10
  · exact hv.symm ▸ k932_11
  · exact hv.symm ▸ k932_12
  · exact hv.symm ▸ k932_13
  · exact hv.symm ▸ k932_14
  · exact hv.symm ▸ k932_15
#print axioms close932
end AK3.Cost13.Batch
