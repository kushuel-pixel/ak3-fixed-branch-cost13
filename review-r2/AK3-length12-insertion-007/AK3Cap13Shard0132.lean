import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix132 : List Int := [-1,6,6,1,-6,-1]
private def w132_0 : List Int := [6,-1,-6,-6,-1,-1,-1,6,6,1,-6,-1]
private theorem k132_0 : ClosedSkeleton12 w132_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_1 : List Int := [6,-1,6,6,-1,-1,-1,6,6,1,-6,-1]
private theorem k132_1 : ClosedSkeleton12 w132_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_2 : List Int := [1,-6,-6,1,-6,-1,-1,6,6,1,-6,-1]
private theorem k132_2 : ClosedSkeleton12 w132_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_3 : List Int := [-6,-1,6,-1,-1,6,-1,6,6,1,-6,-1]
private theorem k132_3 : ClosedSkeleton12 w132_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_4 : List Int := [1,-6,-6,-6,-1,6,-1,6,6,1,-6,-1]
private theorem k132_4 : ClosedSkeleton12 w132_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_5 : List Int := [1,6,6,6,-1,6,-1,6,6,1,-6,-1]
private theorem k132_5 : ClosedSkeleton12 w132_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w132_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w132_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w132_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w132_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w132_5 28 (by decide +kernel))
private def w132_6 : List Int := [-1,-6,-6,-6,1,6,-1,6,6,1,-6,-1]
private theorem k132_6 : ClosedSkeleton12 w132_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_7 : List Int := [6,6,-1,6,1,6,-1,6,6,1,-6,-1]
private theorem k132_7 : ClosedSkeleton12 w132_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_8 : List Int := [-1,6,6,6,1,6,-1,6,6,1,-6,-1]
private theorem k132_8 : ClosedSkeleton12 w132_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_9 : List Int := [-6,-1,-1,-1,6,6,-1,6,6,1,-6,-1]
private theorem k132_9 : ClosedSkeleton12 w132_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_10 : List Int := [-6,1,1,1,6,6,-1,6,6,1,-6,-1]
private theorem k132_10 : ClosedSkeleton12 w132_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_11 : List Int := [1,1,-6,1,6,6,-1,6,6,1,-6,-1]
private theorem k132_11 : ClosedSkeleton12 w132_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket132 : List (List Int) := [w132_0,w132_1,w132_2,w132_3,w132_4,w132_5,w132_6,w132_7,w132_8,w132_9,w132_10,w132_11]
private theorem cov132 : dfaShardWords suffix132 6 = bucket132 := by decide +kernel
theorem close132 (v : List Int) (hv : v ∈ dfaShardWords suffix132 6) : ClosedSkeleton12 v := by
  rw [cov132] at hv
  simp only [bucket132,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k132_0
  · exact hv.symm ▸ k132_1
  · exact hv.symm ▸ k132_2
  · exact hv.symm ▸ k132_3
  · exact hv.symm ▸ k132_4
  · exact hv.symm ▸ k132_5
  · exact hv.symm ▸ k132_6
  · exact hv.symm ▸ k132_7
  · exact hv.symm ▸ k132_8
  · exact hv.symm ▸ k132_9
  · exact hv.symm ▸ k132_10
  · exact hv.symm ▸ k132_11
#print axioms close132
end AK3.Cost13.Batch
