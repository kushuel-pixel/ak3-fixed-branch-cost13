import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix542 : List Int := [6,-1,-1,6,-1,-6]
private def w542_0 : List Int := [6,-1,-6,1,-6,-1,6,-1,-1,6,-1,-6]
private theorem k542_0 : ClosedSkeleton12 w542_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_1 : List Int := [6,-1,6,1,-6,-1,6,-1,-1,6,-1,-6]
private theorem k542_1 : ClosedSkeleton12 w542_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_2 : List Int := [-1,-6,-1,-1,6,-1,6,-1,-1,6,-1,-6]
private theorem k542_2 : ClosedSkeleton12 w542_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_3 : List Int := [6,1,6,-1,-6,1,6,-1,-1,6,-1,-6]
private theorem k542_3 : ClosedSkeleton12 w542_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_4 : List Int := [1,-6,-1,-1,6,1,6,-1,-1,6,-1,-6]
private theorem k542_4 : ClosedSkeleton12 w542_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_5 : List Int := [1,-6,1,1,6,1,6,-1,-1,6,-1,-6]
private theorem k542_5 : ClosedSkeleton12 w542_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_6 : List Int := [-6,-1,-1,-1,-1,6,6,-1,-1,6,-1,-6]
private theorem k542_6 : ClosedSkeleton12 w542_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket542 : List (List Int) := [w542_0,w542_1,w542_2,w542_3,w542_4,w542_5,w542_6]
private theorem cov542 : dfaShardWords suffix542 6 = bucket542 := by decide +kernel
theorem close542 (v : List Int) (hv : v ∈ dfaShardWords suffix542 6) : ClosedSkeleton12 v := by
  rw [cov542] at hv
  simp only [bucket542,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k542_0
  · exact hv.symm ▸ k542_1
  · exact hv.symm ▸ k542_2
  · exact hv.symm ▸ k542_3
  · exact hv.symm ▸ k542_4
  · exact hv.symm ▸ k542_5
  · exact hv.symm ▸ k542_6
#print axioms close542
end AK3.Cost13.Batch
