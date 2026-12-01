import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix954 : List Int := [1,1,1,6,6,6]
private def w954_0 : List Int := [6,1,6,-1,-6,1,1,1,1,6,6,6]
private theorem k954_0 : ClosedSkeleton12 w954_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_1 : List Int := [1,-6,-1,-1,6,1,1,1,1,6,6,6]
private theorem k954_1 : ClosedSkeleton12 w954_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_2 : List Int := [1,-6,1,1,6,1,1,1,1,6,6,6]
private theorem k954_2 : ClosedSkeleton12 w954_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_3 : List Int := [-1,6,1,-6,-1,-6,1,1,1,6,6,6]
private theorem k954_3 : ClosedSkeleton12 w954_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_4 : List Int := [-1,6,1,6,-1,-6,1,1,1,6,6,6]
private theorem k954_4 : ClosedSkeleton12 w954_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_5 : List Int := [1,6,-1,-6,1,-6,1,1,1,6,6,6]
private theorem k954_5 : ClosedSkeleton12 w954_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_6 : List Int := [6,6,1,1,-6,-6,1,1,1,6,6,6]
private theorem k954_6 : ClosedSkeleton12 w954_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,1,6,6,6]
private theorem k954_7 : ClosedSkeleton12 w954_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket954 : List (List Int) := [w954_0,w954_1,w954_2,w954_3,w954_4,w954_5,w954_6,w954_7]
private theorem cov954 : dfaShardWords suffix954 6 = bucket954 := by decide +kernel
theorem close954 (v : List Int) (hv : v ∈ dfaShardWords suffix954 6) : ClosedSkeleton12 v := by
  rw [cov954] at hv
  simp only [bucket954,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k954_0
  · exact hv.symm ▸ k954_1
  · exact hv.symm ▸ k954_2
  · exact hv.symm ▸ k954_3
  · exact hv.symm ▸ k954_4
  · exact hv.symm ▸ k954_5
  · exact hv.symm ▸ k954_6
  · exact hv.symm ▸ k954_7
#print axioms close954
end AK3.Cost13.Batch
