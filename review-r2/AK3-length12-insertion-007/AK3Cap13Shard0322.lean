import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix322 : List Int := [1,6,6,6,1,1]
private def w322_0 : List Int := [6,1,6,-1,-6,1,1,6,6,6,1,1]
private theorem k322_0 : ClosedSkeleton12 w322_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_1 : List Int := [1,-6,-1,-1,6,1,1,6,6,6,1,1]
private theorem k322_1 : ClosedSkeleton12 w322_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_2 : List Int := [1,-6,1,1,6,1,1,6,6,6,1,1]
private theorem k322_2 : ClosedSkeleton12 w322_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_3 : List Int := [-1,6,1,-6,-1,-6,1,6,6,6,1,1]
private theorem k322_3 : ClosedSkeleton12 w322_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_4 : List Int := [-1,6,1,6,-1,-6,1,6,6,6,1,1]
private theorem k322_4 : ClosedSkeleton12 w322_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_5 : List Int := [1,6,-1,-6,1,-6,1,6,6,6,1,1]
private theorem k322_5 : ClosedSkeleton12 w322_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_6 : List Int := [6,6,1,1,-6,-6,1,6,6,6,1,1]
private theorem k322_6 : ClosedSkeleton12 w322_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_7 : List Int := [-6,-1,-1,-1,-1,6,1,6,6,6,1,1]
private theorem k322_7 : ClosedSkeleton12 w322_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket322 : List (List Int) := [w322_0,w322_1,w322_2,w322_3,w322_4,w322_5,w322_6,w322_7]
private theorem cov322 : dfaShardWords suffix322 6 = bucket322 := by decide +kernel
theorem close322 (v : List Int) (hv : v ∈ dfaShardWords suffix322 6) : ClosedSkeleton12 v := by
  rw [cov322] at hv
  simp only [bucket322,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k322_0
  · exact hv.symm ▸ k322_1
  · exact hv.symm ▸ k322_2
  · exact hv.symm ▸ k322_3
  · exact hv.symm ▸ k322_4
  · exact hv.symm ▸ k322_5
  · exact hv.symm ▸ k322_6
  · exact hv.symm ▸ k322_7
#print axioms close322
end AK3.Cost13.Batch
