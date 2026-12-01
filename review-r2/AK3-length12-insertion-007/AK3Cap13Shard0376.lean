import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix376 : List Int := [1,6,6,1,-6,1]
private def w376_0 : List Int := [-1,6,-1,-6,1,1,1,6,6,1,-6,1]
private theorem k376_0 : ClosedSkeleton12 w376_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_1 : List Int := [1,6,-1,6,1,1,1,6,6,1,-6,1]
private theorem k376_1 : ClosedSkeleton12 w376_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_2 : List Int := [6,6,-1,-1,-6,1,1,6,6,1,-6,1]
private theorem k376_2 : ClosedSkeleton12 w376_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_3 : List Int := [-1,6,6,-1,-6,1,1,6,6,1,-6,1]
private theorem k376_3 : ClosedSkeleton12 w376_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_4 : List Int := [-6,-1,-1,6,6,1,1,6,6,1,-6,1]
private theorem k376_4 : ClosedSkeleton12 w376_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_5 : List Int := [-6,-6,-1,-6,-1,-6,1,6,6,1,-6,1]
private theorem k376_5 : ClosedSkeleton12 w376_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_6 : List Int := [-6,-6,-1,6,-1,-6,1,6,6,1,-6,1]
private theorem k376_6 : ClosedSkeleton12 w376_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_7 : List Int := [6,-1,-6,1,1,-6,1,6,6,1,-6,1]
private theorem k376_7 : ClosedSkeleton12 w376_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_8 : List Int := [6,-1,6,1,1,-6,1,6,6,1,-6,1]
private theorem k376_8 : ClosedSkeleton12 w376_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_9 : List Int := [-1,-1,-1,6,1,-6,1,6,6,1,-6,1]
private theorem k376_9 : ClosedSkeleton12 w376_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_10 : List Int := [1,1,1,6,1,-6,1,6,6,1,-6,1]
private theorem k376_10 : ClosedSkeleton12 w376_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_11 : List Int := [-1,-1,6,1,-6,-6,1,6,6,1,-6,1]
private theorem k376_11 : ClosedSkeleton12 w376_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_12 : List Int := [6,1,-6,-6,-6,-6,1,6,6,1,-6,1]
private theorem k376_12 : ClosedSkeleton12 w376_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket376 : List (List Int) := [w376_0,w376_1,w376_2,w376_3,w376_4,w376_5,w376_6,w376_7,w376_8,w376_9,w376_10,w376_11,w376_12]
private theorem cov376 : dfaShardWords suffix376 6 = bucket376 := by decide +kernel
theorem close376 (v : List Int) (hv : v ∈ dfaShardWords suffix376 6) : ClosedSkeleton12 v := by
  rw [cov376] at hv
  simp only [bucket376,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k376_0
  · exact hv.symm ▸ k376_1
  · exact hv.symm ▸ k376_2
  · exact hv.symm ▸ k376_3
  · exact hv.symm ▸ k376_4
  · exact hv.symm ▸ k376_5
  · exact hv.symm ▸ k376_6
  · exact hv.symm ▸ k376_7
  · exact hv.symm ▸ k376_8
  · exact hv.symm ▸ k376_9
  · exact hv.symm ▸ k376_10
  · exact hv.symm ▸ k376_11
  · exact hv.symm ▸ k376_12
#print axioms close376
end AK3.Cost13.Batch
