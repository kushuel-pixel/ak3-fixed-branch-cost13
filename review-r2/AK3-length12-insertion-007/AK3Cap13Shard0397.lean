import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix397 : List Int := [-6,-1,-6,-6,-6,1]
private def w397_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-1,-6,-6,-6,1]
private theorem k397_0 : ClosedSkeleton12 w397_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_1 : ClosedSkeleton12 w397_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_2 : ClosedSkeleton12 w397_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_3 : List Int := [-1,6,-1,-1,6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_3 : ClosedSkeleton12 w397_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_4 : List Int := [-6,-1,-6,1,6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_4 : ClosedSkeleton12 w397_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_5 : List Int := [-1,-6,-6,1,1,1,-6,-1,-6,-6,-6,1]
private theorem k397_5 : ClosedSkeleton12 w397_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_6 : List Int := [1,6,1,1,-6,1,-6,-1,-6,-6,-6,1]
private theorem k397_6 : ClosedSkeleton12 w397_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_7 : List Int := [6,1,6,1,-6,1,-6,-1,-6,-6,-6,1]
private theorem k397_7 : ClosedSkeleton12 w397_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_8 : List Int := [-6,1,-6,-1,6,1,-6,-1,-6,-6,-6,1]
private theorem k397_8 : ClosedSkeleton12 w397_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_9 : List Int := [6,1,-6,1,6,1,-6,-1,-6,-6,-6,1]
private theorem k397_9 : ClosedSkeleton12 w397_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-1,-6,-6,-6,1]
private theorem k397_10 : ClosedSkeleton12 w397_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-1,-6,-6,-6,1]
private theorem k397_11 : ClosedSkeleton12 w397_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket397 : List (List Int) := [w397_0,w397_1,w397_2,w397_3,w397_4,w397_5,w397_6,w397_7,w397_8,w397_9,w397_10,w397_11]
private theorem cov397 : dfaShardWords suffix397 6 = bucket397 := by decide +kernel
theorem close397 (v : List Int) (hv : v ∈ dfaShardWords suffix397 6) : ClosedSkeleton12 v := by
  rw [cov397] at hv
  simp only [bucket397,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k397_0
  · exact hv.symm ▸ k397_1
  · exact hv.symm ▸ k397_2
  · exact hv.symm ▸ k397_3
  · exact hv.symm ▸ k397_4
  · exact hv.symm ▸ k397_5
  · exact hv.symm ▸ k397_6
  · exact hv.symm ▸ k397_7
  · exact hv.symm ▸ k397_8
  · exact hv.symm ▸ k397_9
  · exact hv.symm ▸ k397_10
  · exact hv.symm ▸ k397_11
#print axioms close397
end AK3.Cost13.Batch
