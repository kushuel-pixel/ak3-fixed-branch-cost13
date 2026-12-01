import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix471 : List Int := [-1,-6,1,6,6,1]
private def w471_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-6,1,6,6,1]
private theorem k471_0 : ClosedSkeleton12 w471_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_1 : List Int := [6,-1,6,-1,-6,-1,-1,-6,1,6,6,1]
private theorem k471_1 : ClosedSkeleton12 w471_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_2 : List Int := [1,6,-1,-1,6,-1,-1,-6,1,6,6,1]
private theorem k471_2 : ClosedSkeleton12 w471_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_3 : List Int := [-6,-6,1,6,6,-1,-1,-6,1,6,6,1]
private theorem k471_3 : ClosedSkeleton12 w471_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_4 : List Int := [-6,1,1,1,1,-6,-1,-6,1,6,6,1]
private theorem k471_4 : ClosedSkeleton12 w471_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_5 : List Int := [1,1,-6,1,1,-6,-1,-6,1,6,6,1]
private theorem k471_5 : ClosedSkeleton12 w471_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_6 : List Int := [-6,1,-6,-6,-1,6,-1,-6,1,6,6,1]
private theorem k471_6 : ClosedSkeleton12 w471_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w471_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w471_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w471_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w471_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w471_6 28 (by decide +kernel))
private def w471_7 : List Int := [-1,-6,-1,6,-1,6,-1,-6,1,6,6,1]
private theorem k471_7 : ClosedSkeleton12 w471_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_8 : List Int := [-6,1,-6,-6,1,6,-1,-6,1,6,6,1]
private theorem k471_8 : ClosedSkeleton12 w471_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_9 : List Int := [-1,-6,-1,6,1,6,-1,-6,1,6,6,1]
private theorem k471_9 : ClosedSkeleton12 w471_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_10 : List Int := [6,6,-1,-1,6,6,-1,-6,1,6,6,1]
private theorem k471_10 : ClosedSkeleton12 w471_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_11 : List Int := [-1,6,6,-1,6,6,-1,-6,1,6,6,1]
private theorem k471_11 : ClosedSkeleton12 w471_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket471 : List (List Int) := [w471_0,w471_1,w471_2,w471_3,w471_4,w471_5,w471_6,w471_7,w471_8,w471_9,w471_10,w471_11]
private theorem cov471 : dfaShardWords suffix471 6 = bucket471 := by decide +kernel
theorem close471 (v : List Int) (hv : v ∈ dfaShardWords suffix471 6) : ClosedSkeleton12 v := by
  rw [cov471] at hv
  simp only [bucket471,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k471_0
  · exact hv.symm ▸ k471_1
  · exact hv.symm ▸ k471_2
  · exact hv.symm ▸ k471_3
  · exact hv.symm ▸ k471_4
  · exact hv.symm ▸ k471_5
  · exact hv.symm ▸ k471_6
  · exact hv.symm ▸ k471_7
  · exact hv.symm ▸ k471_8
  · exact hv.symm ▸ k471_9
  · exact hv.symm ▸ k471_10
  · exact hv.symm ▸ k471_11
#print axioms close471
end AK3.Cost13.Batch
