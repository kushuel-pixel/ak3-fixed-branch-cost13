import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix766 : List Int := [-6,1,1,-6,-1,6]
private def w766_0 : List Int := [1,-6,-6,-1,-1,-1,-6,1,1,-6,-1,6]
private theorem k766_0 : ClosedSkeleton12 w766_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_1 : List Int := [-6,1,-6,1,-6,-1,-6,1,1,-6,-1,6]
private theorem k766_1 : ClosedSkeleton12 w766_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_2 : List Int := [-6,-6,1,-6,-6,-1,-6,1,1,-6,-1,6]
private theorem k766_2 : ClosedSkeleton12 w766_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_3 : List Int := [6,-1,-6,-1,6,-1,-6,1,1,-6,-1,6]
private theorem k766_3 : ClosedSkeleton12 w766_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_4 : List Int := [6,-1,6,-1,6,-1,-6,1,1,-6,-1,6]
private theorem k766_4 : ClosedSkeleton12 w766_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_5 : List Int := [1,-6,-6,1,1,1,-6,1,1,-6,-1,6]
private theorem k766_5 : ClosedSkeleton12 w766_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_6 : List Int := [6,-1,-1,6,1,1,-6,1,1,-6,-1,6]
private theorem k766_6 : ClosedSkeleton12 w766_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_7 : List Int := [-6,1,-6,-1,-6,1,-6,1,1,-6,-1,6]
private theorem k766_7 : ClosedSkeleton12 w766_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_8 : List Int := [6,1,-6,1,-6,1,-6,1,1,-6,-1,6]
private theorem k766_8 : ClosedSkeleton12 w766_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_9 : List Int := [-6,-1,-6,-1,6,1,-6,1,1,-6,-1,6]
private theorem k766_9 : ClosedSkeleton12 w766_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_10 : List Int := [-1,6,1,1,6,1,-6,1,1,-6,-1,6]
private theorem k766_10 : ClosedSkeleton12 w766_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,1,1,-6,-1,6]
private theorem k766_11 : ClosedSkeleton12 w766_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_12 : List Int := [-1,-1,-6,1,1,-6,-6,1,1,-6,-1,6]
private theorem k766_12 : ClosedSkeleton12 w766_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_13 : List Int := [1,1,1,1,-6,-6,-6,1,1,-6,-1,6]
private theorem k766_13 : ClosedSkeleton12 w766_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket766 : List (List Int) := [w766_0,w766_1,w766_2,w766_3,w766_4,w766_5,w766_6,w766_7,w766_8,w766_9,w766_10,w766_11,w766_12,w766_13]
private theorem cov766 : dfaShardWords suffix766 6 = bucket766 := by decide +kernel
theorem close766 (v : List Int) (hv : v ∈ dfaShardWords suffix766 6) : ClosedSkeleton12 v := by
  rw [cov766] at hv
  simp only [bucket766,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k766_0
  · exact hv.symm ▸ k766_1
  · exact hv.symm ▸ k766_2
  · exact hv.symm ▸ k766_3
  · exact hv.symm ▸ k766_4
  · exact hv.symm ▸ k766_5
  · exact hv.symm ▸ k766_6
  · exact hv.symm ▸ k766_7
  · exact hv.symm ▸ k766_8
  · exact hv.symm ▸ k766_9
  · exact hv.symm ▸ k766_10
  · exact hv.symm ▸ k766_11
  · exact hv.symm ▸ k766_12
  · exact hv.symm ▸ k766_13
#print axioms close766
end AK3.Cost13.Batch
