import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix459 : List Int := [-1,-1,-1,6,6,1]
private def w459_0 : List Int := [1,6,6,-1,-1,-6,-1,-1,-1,6,6,1]
private theorem k459_0 : ClosedSkeleton12 w459_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_1 : List Int := [-1,-1,6,6,-1,-6,-1,-1,-1,6,6,1]
private theorem k459_1 : ClosedSkeleton12 w459_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_2 : List Int := [1,6,6,1,1,-6,-1,-1,-1,6,6,1]
private theorem k459_2 : ClosedSkeleton12 w459_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_3 : List Int := [-1,-1,6,6,1,-6,-1,-1,-1,6,6,1]
private theorem k459_3 : ClosedSkeleton12 w459_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_4 : List Int := [-6,-1,6,-1,-6,-6,-1,-1,-1,6,6,1]
private theorem k459_4 : ClosedSkeleton12 w459_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_5 : List Int := [1,-6,-6,-6,-6,-6,-1,-1,-1,6,6,1]
private theorem k459_5 : ClosedSkeleton12 w459_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_6 : List Int := [-1,-1,-1,-1,-1,6,-1,-1,-1,6,6,1]
private theorem k459_6 : ClosedSkeleton12 w459_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_7 : List Int := [-6,1,1,6,-1,6,-1,-1,-1,6,6,1]
private theorem k459_7 : ClosedSkeleton12 w459_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_8 : List Int := [1,-6,-1,-1,6,6,-1,-1,-1,6,6,1]
private theorem k459_8 : ClosedSkeleton12 w459_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_9 : List Int := [1,-6,1,1,6,6,-1,-1,-1,6,6,1]
private theorem k459_9 : ClosedSkeleton12 w459_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket459 : List (List Int) := [w459_0,w459_1,w459_2,w459_3,w459_4,w459_5,w459_6,w459_7,w459_8,w459_9]
private theorem cov459 : dfaShardWords suffix459 6 = bucket459 := by decide +kernel
theorem close459 (v : List Int) (hv : v ∈ dfaShardWords suffix459 6) : ClosedSkeleton12 v := by
  rw [cov459] at hv
  simp only [bucket459,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k459_0
  · exact hv.symm ▸ k459_1
  · exact hv.symm ▸ k459_2
  · exact hv.symm ▸ k459_3
  · exact hv.symm ▸ k459_4
  · exact hv.symm ▸ k459_5
  · exact hv.symm ▸ k459_6
  · exact hv.symm ▸ k459_7
  · exact hv.symm ▸ k459_8
  · exact hv.symm ▸ k459_9
#print axioms close459
end AK3.Cost13.Batch
