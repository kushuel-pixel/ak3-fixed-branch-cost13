import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix900 : List Int := [-1,-1,-6,-1,6,6]
private def w900_0 : List Int := [1,1,6,-1,-1,-1,-1,-1,-6,-1,6,6]
private theorem k900_0 : ClosedSkeleton12 w900_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_1 : List Int := [1,6,-1,-6,-1,-1,-1,-1,-6,-1,6,6]
private theorem k900_1 : ClosedSkeleton12 w900_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-1,-6,-1,6,6]
private theorem k900_2 : ClosedSkeleton12 w900_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_3 : List Int := [-1,-6,-6,1,6,-1,-1,-1,-6,-1,6,6]
private theorem k900_3 : ClosedSkeleton12 w900_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-1,-6,-1,6,6]
private theorem k900_4 : ClosedSkeleton12 w900_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-1,-6,-1,6,6]
private theorem k900_5 : ClosedSkeleton12 w900_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_6 : List Int := [1,1,1,-6,-1,-6,-1,-1,-6,-1,6,6]
private theorem k900_6 : ClosedSkeleton12 w900_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_7 : List Int := [-1,-6,1,1,1,-6,-1,-1,-6,-1,6,6]
private theorem k900_7 : ClosedSkeleton12 w900_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-1,-6,-1,6,6]
private theorem k900_8 : ClosedSkeleton12 w900_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_9 : List Int := [6,6,6,-1,-6,-6,-1,-1,-6,-1,6,6]
private theorem k900_9 : ClosedSkeleton12 w900_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-1,-6,-1,6,6]
private theorem k900_10 : ClosedSkeleton12 w900_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_11 : List Int := [1,-6,-6,-6,1,6,-1,-1,-6,-1,6,6]
private theorem k900_11 : ClosedSkeleton12 w900_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_12 : List Int := [1,6,6,6,1,6,-1,-1,-6,-1,6,6]
private theorem k900_12 : ClosedSkeleton12 w900_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket900 : List (List Int) := [w900_0,w900_1,w900_2,w900_3,w900_4,w900_5,w900_6,w900_7,w900_8,w900_9,w900_10,w900_11,w900_12]
private theorem cov900 : dfaShardWords suffix900 6 = bucket900 := by decide +kernel
theorem close900 (v : List Int) (hv : v ∈ dfaShardWords suffix900 6) : ClosedSkeleton12 v := by
  rw [cov900] at hv
  simp only [bucket900,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k900_0
  · exact hv.symm ▸ k900_1
  · exact hv.symm ▸ k900_2
  · exact hv.symm ▸ k900_3
  · exact hv.symm ▸ k900_4
  · exact hv.symm ▸ k900_5
  · exact hv.symm ▸ k900_6
  · exact hv.symm ▸ k900_7
  · exact hv.symm ▸ k900_8
  · exact hv.symm ▸ k900_9
  · exact hv.symm ▸ k900_10
  · exact hv.symm ▸ k900_11
  · exact hv.symm ▸ k900_12
#print axioms close900
end AK3.Cost13.Batch
