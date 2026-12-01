import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix53 : List Int := [-6,-6,-6,-6,-1,-1]
private def w53_0 : List Int := [-6,-6,1,6,1,1,-6,-6,-6,-6,-1,-1]
private theorem k53_0 : ClosedSkeleton12 w53_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_1 : List Int := [-1,6,-1,-6,-6,1,-6,-6,-6,-6,-1,-1]
private theorem k53_1 : ClosedSkeleton12 w53_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_2 : List Int := [1,1,6,-1,6,1,-6,-6,-6,-6,-1,-1]
private theorem k53_2 : ClosedSkeleton12 w53_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_3 : List Int := [1,6,6,-1,-1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_3 : ClosedSkeleton12 w53_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_4 : List Int := [-1,-1,6,6,-1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_4 : ClosedSkeleton12 w53_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_5 : List Int := [1,6,6,1,1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_5 : ClosedSkeleton12 w53_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_6 : List Int := [-1,-1,6,6,1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_6 : ClosedSkeleton12 w53_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_7 : ClosedSkeleton12 w53_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_8 : ClosedSkeleton12 w53_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket53 : List (List Int) := [w53_0,w53_1,w53_2,w53_3,w53_4,w53_5,w53_6,w53_7,w53_8]
private theorem cov53 : dfaShardWords suffix53 6 = bucket53 := by decide +kernel
theorem close53 (v : List Int) (hv : v ∈ dfaShardWords suffix53 6) : ClosedSkeleton12 v := by
  rw [cov53] at hv
  simp only [bucket53,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k53_0
  · exact hv.symm ▸ k53_1
  · exact hv.symm ▸ k53_2
  · exact hv.symm ▸ k53_3
  · exact hv.symm ▸ k53_4
  · exact hv.symm ▸ k53_5
  · exact hv.symm ▸ k53_6
  · exact hv.symm ▸ k53_7
  · exact hv.symm ▸ k53_8
#print axioms close53
end AK3.Cost13.Batch
