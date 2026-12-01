import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix917 : List Int := [6,6,6,-1,6,6]
private def w917_0 : List Int := [-6,-1,6,6,-1,-1,6,6,6,-1,6,6]
private theorem k917_0 : ClosedSkeleton12 w917_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_1 : List Int := [1,-6,-6,-1,-6,-1,6,6,6,-1,6,6]
private theorem k917_1 : ClosedSkeleton12 w917_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_2 : List Int := [1,6,-1,-6,1,1,6,6,6,-1,6,6]
private theorem k917_2 : ClosedSkeleton12 w917_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_3 : List Int := [6,6,1,1,-6,1,6,6,6,-1,6,6]
private theorem k917_3 : ClosedSkeleton12 w917_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_4 : List Int := [-1,-1,-1,-1,6,1,6,6,6,-1,6,6]
private theorem k917_4 : ClosedSkeleton12 w917_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_5 : List Int := [-6,1,1,6,6,1,6,6,6,-1,6,6]
private theorem k917_5 : ClosedSkeleton12 w917_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_6 : List Int := [-6,-1,-6,-1,-1,6,6,6,6,-1,6,6]
private theorem k917_6 : ClosedSkeleton12 w917_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_7 : List Int := [6,6,-1,-6,1,6,6,6,6,-1,6,6]
private theorem k917_7 : ClosedSkeleton12 w917_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_8 : List Int := [1,1,6,1,6,6,6,6,6,-1,6,6]
private theorem k917_8 : ClosedSkeleton12 w917_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_9 : List Int := [-1,6,1,6,6,6,6,6,6,-1,6,6]
private theorem k917_9 : ClosedSkeleton12 w917_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket917 : List (List Int) := [w917_0,w917_1,w917_2,w917_3,w917_4,w917_5,w917_6,w917_7,w917_8,w917_9]
private theorem cov917 : dfaShardWords suffix917 6 = bucket917 := by decide +kernel
theorem close917 (v : List Int) (hv : v ∈ dfaShardWords suffix917 6) : ClosedSkeleton12 v := by
  rw [cov917] at hv
  simp only [bucket917,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k917_0
  · exact hv.symm ▸ k917_1
  · exact hv.symm ▸ k917_2
  · exact hv.symm ▸ k917_3
  · exact hv.symm ▸ k917_4
  · exact hv.symm ▸ k917_5
  · exact hv.symm ▸ k917_6
  · exact hv.symm ▸ k917_7
  · exact hv.symm ▸ k917_8
  · exact hv.symm ▸ k917_9
#print axioms close917
end AK3.Cost13.Batch
