import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix475 : List Int := [1,6,1,6,6,1]
private def w475_0 : List Int := [6,6,-1,6,6,1,1,6,1,6,6,1]
private theorem k475_0 : ClosedSkeleton12 w475_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_1 : List Int := [-1,6,6,6,6,1,1,6,1,6,6,1]
private theorem k475_1 : ClosedSkeleton12 w475_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_2 : List Int := [1,1,6,-1,-1,-6,1,6,1,6,6,1]
private theorem k475_2 : ClosedSkeleton12 w475_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_3 : List Int := [1,6,-1,-6,-1,-6,1,6,1,6,6,1]
private theorem k475_3 : ClosedSkeleton12 w475_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_4 : List Int := [-6,-1,6,6,1,-6,1,6,1,6,6,1]
private theorem k475_4 : ClosedSkeleton12 w475_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_5 : List Int := [-1,-6,-6,1,-6,-6,1,6,1,6,6,1]
private theorem k475_5 : ClosedSkeleton12 w475_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_6 : List Int := [1,1,6,-1,-1,6,1,6,1,6,6,1]
private theorem k475_6 : ClosedSkeleton12 w475_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_7 : List Int := [1,6,-1,-6,-1,6,1,6,1,6,6,1]
private theorem k475_7 : ClosedSkeleton12 w475_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_8 : List Int := [-6,-1,6,6,1,6,1,6,1,6,6,1]
private theorem k475_8 : ClosedSkeleton12 w475_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_9 : List Int := [-1,-6,-6,1,6,6,1,6,1,6,6,1]
private theorem k475_9 : ClosedSkeleton12 w475_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket475 : List (List Int) := [w475_0,w475_1,w475_2,w475_3,w475_4,w475_5,w475_6,w475_7,w475_8,w475_9]
private theorem cov475 : dfaShardWords suffix475 6 = bucket475 := by decide +kernel
theorem close475 (v : List Int) (hv : v ∈ dfaShardWords suffix475 6) : ClosedSkeleton12 v := by
  rw [cov475] at hv
  simp only [bucket475,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k475_0
  · exact hv.symm ▸ k475_1
  · exact hv.symm ▸ k475_2
  · exact hv.symm ▸ k475_3
  · exact hv.symm ▸ k475_4
  · exact hv.symm ▸ k475_5
  · exact hv.symm ▸ k475_6
  · exact hv.symm ▸ k475_7
  · exact hv.symm ▸ k475_8
  · exact hv.symm ▸ k475_9
#print axioms close475
end AK3.Cost13.Batch
