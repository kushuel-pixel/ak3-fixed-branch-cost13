import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix685 : List Int := [-6,-1,-6,1,-6,-6]
private def w685_0 : List Int := [6,-1,-6,-1,-6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_0 : ClosedSkeleton12 w685_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_1 : List Int := [6,-1,6,-1,-6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_1 : ClosedSkeleton12 w685_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_2 : List Int := [1,6,-1,-1,6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_2 : ClosedSkeleton12 w685_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_3 : List Int := [-6,-6,1,6,6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_3 : ClosedSkeleton12 w685_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_4 : List Int := [6,-1,-1,-6,1,1,-6,-1,-6,1,-6,-6]
private theorem k685_4 : ClosedSkeleton12 w685_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_5 : List Int := [-6,-1,-6,-1,-6,1,-6,-1,-6,1,-6,-6]
private theorem k685_5 : ClosedSkeleton12 w685_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_6 : List Int := [-1,6,1,1,-6,1,-6,-1,-6,1,-6,-6]
private theorem k685_6 : ClosedSkeleton12 w685_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_7 : List Int := [1,6,1,1,6,1,-6,-1,-6,1,-6,-6]
private theorem k685_7 : ClosedSkeleton12 w685_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_8 : List Int := [6,1,6,1,6,1,-6,-1,-6,1,-6,-6]
private theorem k685_8 : ClosedSkeleton12 w685_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_9 : List Int := [-6,1,1,1,1,-6,-6,-1,-6,1,-6,-6]
private theorem k685_9 : ClosedSkeleton12 w685_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_10 : List Int := [1,1,-6,1,1,-6,-6,-1,-6,1,-6,-6]
private theorem k685_10 : ClosedSkeleton12 w685_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket685 : List (List Int) := [w685_0,w685_1,w685_2,w685_3,w685_4,w685_5,w685_6,w685_7,w685_8,w685_9,w685_10]
private theorem cov685 : dfaShardWords suffix685 6 = bucket685 := by decide +kernel
theorem close685 (v : List Int) (hv : v ∈ dfaShardWords suffix685 6) : ClosedSkeleton12 v := by
  rw [cov685] at hv
  simp only [bucket685,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k685_0
  · exact hv.symm ▸ k685_1
  · exact hv.symm ▸ k685_2
  · exact hv.symm ▸ k685_3
  · exact hv.symm ▸ k685_4
  · exact hv.symm ▸ k685_5
  · exact hv.symm ▸ k685_6
  · exact hv.symm ▸ k685_7
  · exact hv.symm ▸ k685_8
  · exact hv.symm ▸ k685_9
  · exact hv.symm ▸ k685_10
#print axioms close685
end AK3.Cost13.Batch
