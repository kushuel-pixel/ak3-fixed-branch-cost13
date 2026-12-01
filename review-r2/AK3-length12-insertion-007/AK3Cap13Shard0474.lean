import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix474 : List Int := [-1,6,1,6,6,1]
private def w474_0 : List Int := [-1,-6,-6,-1,-1,-1,-1,6,1,6,6,1]
private theorem k474_0 : ClosedSkeleton12 w474_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_1 : List Int := [-1,6,-1,-1,-6,-1,-1,6,1,6,6,1]
private theorem k474_1 : ClosedSkeleton12 w474_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_2 : List Int := [-6,-1,-6,1,-6,-1,-1,6,1,6,6,1]
private theorem k474_2 : ClosedSkeleton12 w474_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_3 : List Int := [-1,6,-1,-1,6,-1,-1,6,1,6,6,1]
private theorem k474_3 : ClosedSkeleton12 w474_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_4 : List Int := [-6,-1,-6,1,6,-1,-1,6,1,6,6,1]
private theorem k474_4 : ClosedSkeleton12 w474_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_5 : List Int := [-6,-1,-1,-1,-1,-6,-1,6,1,6,6,1]
private theorem k474_5 : ClosedSkeleton12 w474_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_6 : List Int := [-1,-1,-1,-1,-6,-6,-1,6,1,6,6,1]
private theorem k474_6 : ClosedSkeleton12 w474_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_7 : List Int := [-1,-6,1,6,-1,6,-1,6,1,6,6,1]
private theorem k474_7 : ClosedSkeleton12 w474_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_8 : List Int := [-6,-6,-6,1,1,6,-1,6,1,6,6,1]
private theorem k474_8 : ClosedSkeleton12 w474_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_9 : List Int := [6,6,6,1,1,6,-1,6,1,6,6,1]
private theorem k474_9 : ClosedSkeleton12 w474_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_10 : List Int := [1,-6,-1,6,1,6,-1,6,1,6,6,1]
private theorem k474_10 : ClosedSkeleton12 w474_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_11 : List Int := [1,-6,1,6,1,6,-1,6,1,6,6,1]
private theorem k474_11 : ClosedSkeleton12 w474_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_12 : List Int := [6,6,1,1,6,6,-1,6,1,6,6,1]
private theorem k474_12 : ClosedSkeleton12 w474_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_13 : List Int := [1,1,6,6,6,6,-1,6,1,6,6,1]
private theorem k474_13 : ClosedSkeleton12 w474_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket474 : List (List Int) := [w474_0,w474_1,w474_2,w474_3,w474_4,w474_5,w474_6,w474_7,w474_8,w474_9,w474_10,w474_11,w474_12,w474_13]
private theorem cov474 : dfaShardWords suffix474 6 = bucket474 := by decide +kernel
theorem close474 (v : List Int) (hv : v ∈ dfaShardWords suffix474 6) : ClosedSkeleton12 v := by
  rw [cov474] at hv
  simp only [bucket474,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k474_0
  · exact hv.symm ▸ k474_1
  · exact hv.symm ▸ k474_2
  · exact hv.symm ▸ k474_3
  · exact hv.symm ▸ k474_4
  · exact hv.symm ▸ k474_5
  · exact hv.symm ▸ k474_6
  · exact hv.symm ▸ k474_7
  · exact hv.symm ▸ k474_8
  · exact hv.symm ▸ k474_9
  · exact hv.symm ▸ k474_10
  · exact hv.symm ▸ k474_11
  · exact hv.symm ▸ k474_12
  · exact hv.symm ▸ k474_13
#print axioms close474
end AK3.Cost13.Batch
