import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix842 : List Int := [-6,-6,-1,-6,1,6]
private def w842_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-6,-1,-6,1,6]
private theorem k842_0 : ClosedSkeleton12 w842_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-6,-1,-6,1,6]
private theorem k842_1 : ClosedSkeleton12 w842_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_2 : List Int := [6,6,6,6,6,1,-6,-6,-1,-6,1,6]
private theorem k842_2 : ClosedSkeleton12 w842_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_3 : List Int := [-6,1,6,-1,-1,-6,-6,-6,-1,-6,1,6]
private theorem k842_3 : ClosedSkeleton12 w842_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_4 : List Int := [6,6,1,6,-1,-6,-6,-6,-1,-6,1,6]
private theorem k842_4 : ClosedSkeleton12 w842_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_5 : List Int := [-6,1,6,1,1,-6,-6,-6,-1,-6,1,6]
private theorem k842_5 : ClosedSkeleton12 w842_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_6 : List Int := [6,6,1,6,1,-6,-6,-6,-1,-6,1,6]
private theorem k842_6 : ClosedSkeleton12 w842_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w842_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-6,-1,-6,1,6]
private theorem k842_7 : ClosedSkeleton12 w842_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket842 : List (List Int) := [w842_0,w842_1,w842_2,w842_3,w842_4,w842_5,w842_6,w842_7]
private theorem cov842 : dfaShardWords suffix842 6 = bucket842 := by decide +kernel
theorem close842 (v : List Int) (hv : v ∈ dfaShardWords suffix842 6) : ClosedSkeleton12 v := by
  rw [cov842] at hv
  simp only [bucket842,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k842_0
  · exact hv.symm ▸ k842_1
  · exact hv.symm ▸ k842_2
  · exact hv.symm ▸ k842_3
  · exact hv.symm ▸ k842_4
  · exact hv.symm ▸ k842_5
  · exact hv.symm ▸ k842_6
  · exact hv.symm ▸ k842_7
#print axioms close842
end AK3.Cost13.Batch
