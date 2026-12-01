import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix609 : List Int := [-1,6,1,-6,1,-6]
private def w609_0 : List Int := [6,-1,-6,-1,-1,-1,-1,6,1,-6,1,-6]
private theorem k609_0 : ClosedSkeleton12 w609_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_1 : List Int := [6,-1,6,-1,-1,-1,-1,6,1,-6,1,-6]
private theorem k609_1 : ClosedSkeleton12 w609_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,6,1,-6,1,-6]
private theorem k609_2 : ClosedSkeleton12 w609_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_3 : List Int := [-6,1,1,1,-6,-1,-1,6,1,-6,1,-6]
private theorem k609_3 : ClosedSkeleton12 w609_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_4 : List Int := [1,1,-6,1,-6,-1,-1,6,1,-6,1,-6]
private theorem k609_4 : ClosedSkeleton12 w609_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_5 : List Int := [-1,-6,1,6,6,-1,-1,6,1,-6,1,-6]
private theorem k609_5 : ClosedSkeleton12 w609_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_6 : List Int := [6,6,6,6,-1,-6,-1,6,1,-6,1,-6]
private theorem k609_6 : ClosedSkeleton12 w609_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,6,1,-6,1,-6]
private theorem k609_7 : ClosedSkeleton12 w609_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_8 : List Int := [6,6,6,6,-1,6,-1,6,1,-6,1,-6]
private theorem k609_8 : ClosedSkeleton12 w609_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_9 : List Int := [-6,-6,-1,6,6,6,-1,6,1,-6,1,-6]
private theorem k609_9 : ClosedSkeleton12 w609_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket609 : List (List Int) := [w609_0,w609_1,w609_2,w609_3,w609_4,w609_5,w609_6,w609_7,w609_8,w609_9]
private theorem cov609 : dfaShardWords suffix609 6 = bucket609 := by decide +kernel
theorem close609 (v : List Int) (hv : v ∈ dfaShardWords suffix609 6) : ClosedSkeleton12 v := by
  rw [cov609] at hv
  simp only [bucket609,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k609_0
  · exact hv.symm ▸ k609_1
  · exact hv.symm ▸ k609_2
  · exact hv.symm ▸ k609_3
  · exact hv.symm ▸ k609_4
  · exact hv.symm ▸ k609_5
  · exact hv.symm ▸ k609_6
  · exact hv.symm ▸ k609_7
  · exact hv.symm ▸ k609_8
  · exact hv.symm ▸ k609_9
#print axioms close609
end AK3.Cost13.Batch
