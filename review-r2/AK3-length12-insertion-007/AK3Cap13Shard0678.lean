import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix678 : List Int := [-1,-6,1,1,-6,-6]
private def w678_0 : List Int := [6,6,-1,-6,-6,-1,-1,-6,1,1,-6,-6]
private theorem k678_0 : ClosedSkeleton12 w678_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_1 : List Int := [6,1,-6,-6,-1,-6,-1,-6,1,1,-6,-6]
private theorem k678_1 : ClosedSkeleton12 w678_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_2 : List Int := [-1,6,-1,6,1,-6,-1,-6,1,1,-6,-6]
private theorem k678_2 : ClosedSkeleton12 w678_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_3 : List Int := [1,6,6,-1,-6,-6,-1,-6,1,1,-6,-6]
private theorem k678_3 : ClosedSkeleton12 w678_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w678_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w678_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w678_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w678_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w678_3 28 (by decide +kernel))
private def w678_4 : List Int := [1,6,6,1,-6,-6,-1,-6,1,1,-6,-6]
private theorem k678_4 : ClosedSkeleton12 w678_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_5 : List Int := [-1,-1,-6,-1,-1,6,-1,-6,1,1,-6,-6]
private theorem k678_5 : ClosedSkeleton12 w678_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_6 : List Int := [-1,-1,-6,1,1,6,-1,-6,1,1,-6,-6]
private theorem k678_6 : ClosedSkeleton12 w678_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket678 : List (List Int) := [w678_0,w678_1,w678_2,w678_3,w678_4,w678_5,w678_6]
private theorem cov678 : dfaShardWords suffix678 6 = bucket678 := by decide +kernel
theorem close678 (v : List Int) (hv : v ∈ dfaShardWords suffix678 6) : ClosedSkeleton12 v := by
  rw [cov678] at hv
  simp only [bucket678,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k678_0
  · exact hv.symm ▸ k678_1
  · exact hv.symm ▸ k678_2
  · exact hv.symm ▸ k678_3
  · exact hv.symm ▸ k678_4
  · exact hv.symm ▸ k678_5
  · exact hv.symm ▸ k678_6
#print axioms close678
end AK3.Cost13.Batch
