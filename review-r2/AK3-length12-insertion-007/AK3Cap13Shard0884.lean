import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix884 : List Int := [6,-1,6,6,1,6]
private def w884_0 : List Int := [-1,-6,-1,-1,-1,-1,6,-1,6,6,1,6]
private theorem k884_0 : ClosedSkeleton12 w884_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_1 : List Int := [-1,-1,-1,-6,-1,-1,6,-1,6,6,1,6]
private theorem k884_1 : ClosedSkeleton12 w884_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_2 : List Int := [1,1,1,-6,-1,-1,6,-1,6,6,1,6]
private theorem k884_2 : ClosedSkeleton12 w884_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_3 : List Int := [-6,-6,-6,-1,-6,-1,6,-1,6,6,1,6]
private theorem k884_3 : ClosedSkeleton12 w884_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_4 : List Int := [6,6,6,-1,-6,-1,6,-1,6,6,1,6]
private theorem k884_4 : ClosedSkeleton12 w884_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_5 : List Int := [-6,-1,-6,-6,-6,-1,6,-1,6,6,1,6]
private theorem k884_5 : ClosedSkeleton12 w884_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_6 : List Int := [-6,-1,6,6,6,-1,6,-1,6,6,1,6]
private theorem k884_6 : ClosedSkeleton12 w884_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_7 : List Int := [6,-1,-1,-1,6,1,6,-1,6,6,1,6]
private theorem k884_7 : ClosedSkeleton12 w884_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_8 : List Int := [6,1,1,1,6,1,6,-1,6,6,1,6]
private theorem k884_8 : ClosedSkeleton12 w884_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_9 : List Int := [6,-1,-1,-6,-1,6,6,-1,6,6,1,6]
private theorem k884_9 : ClosedSkeleton12 w884_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_10 : List Int := [-6,1,6,-1,6,6,6,-1,6,6,1,6]
private theorem k884_10 : ClosedSkeleton12 w884_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_11 : List Int := [-6,1,6,1,6,6,6,-1,6,6,1,6]
private theorem k884_11 : ClosedSkeleton12 w884_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_12 : List Int := [6,6,1,6,6,6,6,-1,6,6,1,6]
private theorem k884_12 : ClosedSkeleton12 w884_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket884 : List (List Int) := [w884_0,w884_1,w884_2,w884_3,w884_4,w884_5,w884_6,w884_7,w884_8,w884_9,w884_10,w884_11,w884_12]
private theorem cov884 : dfaShardWords suffix884 6 = bucket884 := by decide +kernel
theorem close884 (v : List Int) (hv : v ∈ dfaShardWords suffix884 6) : ClosedSkeleton12 v := by
  rw [cov884] at hv
  simp only [bucket884,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k884_0
  · exact hv.symm ▸ k884_1
  · exact hv.symm ▸ k884_2
  · exact hv.symm ▸ k884_3
  · exact hv.symm ▸ k884_4
  · exact hv.symm ▸ k884_5
  · exact hv.symm ▸ k884_6
  · exact hv.symm ▸ k884_7
  · exact hv.symm ▸ k884_8
  · exact hv.symm ▸ k884_9
  · exact hv.symm ▸ k884_10
  · exact hv.symm ▸ k884_11
  · exact hv.symm ▸ k884_12
#print axioms close884
end AK3.Cost13.Batch
