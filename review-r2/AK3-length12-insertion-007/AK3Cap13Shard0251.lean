import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix251 : List Int := [6,6,1,1,1,1]
private def w251_0 : List Int := [-6,-6,1,6,1,1,6,6,1,1,1,1]
private theorem k251_0 : ClosedSkeleton12 w251_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_1 : List Int := [-1,6,-1,-6,-6,1,6,6,1,1,1,1]
private theorem k251_1 : ClosedSkeleton12 w251_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_2 : List Int := [1,1,6,-1,6,1,6,6,1,1,1,1]
private theorem k251_2 : ClosedSkeleton12 w251_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_3 : List Int := [-1,-1,-1,-1,-1,6,6,6,1,1,1,1]
private theorem k251_3 : ClosedSkeleton12 w251_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_4 : List Int := [-6,1,1,6,-1,6,6,6,1,1,1,1]
private theorem k251_4 : ClosedSkeleton12 w251_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_5 : List Int := [1,-6,-1,-1,6,6,6,6,1,1,1,1]
private theorem k251_5 : ClosedSkeleton12 w251_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_6 : List Int := [1,-6,1,1,6,6,6,6,1,1,1,1]
private theorem k251_6 : ClosedSkeleton12 w251_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket251 : List (List Int) := [w251_0,w251_1,w251_2,w251_3,w251_4,w251_5,w251_6]
private theorem cov251 : dfaShardWords suffix251 6 = bucket251 := by decide +kernel
theorem close251 (v : List Int) (hv : v ∈ dfaShardWords suffix251 6) : ClosedSkeleton12 v := by
  rw [cov251] at hv
  simp only [bucket251,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k251_0
  · exact hv.symm ▸ k251_1
  · exact hv.symm ▸ k251_2
  · exact hv.symm ▸ k251_3
  · exact hv.symm ▸ k251_4
  · exact hv.symm ▸ k251_5
  · exact hv.symm ▸ k251_6
#print axioms close251
end AK3.Cost13.Batch
