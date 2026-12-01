import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix915 : List Int := [-1,6,6,-1,6,6]
private def w915_0 : List Int := [-1,6,-1,-1,-1,-1,-1,6,6,-1,6,6]
private theorem k915_0 : ClosedSkeleton12 w915_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_1 : List Int := [-6,-6,-6,-1,6,-1,-1,6,6,-1,6,6]
private theorem k915_1 : ClosedSkeleton12 w915_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_2 : List Int := [6,6,6,-1,6,-1,-1,6,6,-1,6,6]
private theorem k915_2 : ClosedSkeleton12 w915_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_3 : List Int := [-1,-1,-6,-6,-1,-6,-1,6,6,-1,6,6]
private theorem k915_3 : ClosedSkeleton12 w915_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_4 : List Int := [1,-6,-6,1,1,-6,-1,6,6,-1,6,6]
private theorem k915_4 : ClosedSkeleton12 w915_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_5 : List Int := [6,-1,-1,6,1,-6,-1,6,6,-1,6,6]
private theorem k915_5 : ClosedSkeleton12 w915_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_6 : List Int := [-6,1,-6,-1,-6,-6,-1,6,6,-1,6,6]
private theorem k915_6 : ClosedSkeleton12 w915_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_7 : List Int := [6,1,-6,1,-6,-6,-1,6,6,-1,6,6]
private theorem k915_7 : ClosedSkeleton12 w915_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_8 : List Int := [-6,-1,-1,-6,-1,6,-1,6,6,-1,6,6]
private theorem k915_8 : ClosedSkeleton12 w915_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_9 : List Int := [6,-1,-1,-6,1,6,-1,6,6,-1,6,6]
private theorem k915_9 : ClosedSkeleton12 w915_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_10 : List Int := [1,6,1,1,6,6,-1,6,6,-1,6,6]
private theorem k915_10 : ClosedSkeleton12 w915_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_11 : List Int := [6,1,6,1,6,6,-1,6,6,-1,6,6]
private theorem k915_11 : ClosedSkeleton12 w915_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket915 : List (List Int) := [w915_0,w915_1,w915_2,w915_3,w915_4,w915_5,w915_6,w915_7,w915_8,w915_9,w915_10,w915_11]
private theorem cov915 : dfaShardWords suffix915 6 = bucket915 := by decide +kernel
theorem close915 (v : List Int) (hv : v ∈ dfaShardWords suffix915 6) : ClosedSkeleton12 v := by
  rw [cov915] at hv
  simp only [bucket915,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k915_0
  · exact hv.symm ▸ k915_1
  · exact hv.symm ▸ k915_2
  · exact hv.symm ▸ k915_3
  · exact hv.symm ▸ k915_4
  · exact hv.symm ▸ k915_5
  · exact hv.symm ▸ k915_6
  · exact hv.symm ▸ k915_7
  · exact hv.symm ▸ k915_8
  · exact hv.symm ▸ k915_9
  · exact hv.symm ▸ k915_10
  · exact hv.symm ▸ k915_11
#print axioms close915
end AK3.Cost13.Batch
