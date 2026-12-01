import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix163 : List Int := [-6,-1,-1,-1,6,-1]
private def w163_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-1,-1,-1,6,-1]
private theorem k163_0 : ClosedSkeleton12 w163_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 28 (by decide +kernel))
private def w163_1 : List Int := [-6,1,1,6,-1,-1,-6,-1,-1,-1,6,-1]
private theorem k163_1 : ClosedSkeleton12 w163_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_2 : List Int := [6,1,6,-1,-6,-1,-6,-1,-1,-1,6,-1]
private theorem k163_2 : ClosedSkeleton12 w163_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_3 : List Int := [1,-6,-1,-1,6,-1,-6,-1,-1,-1,6,-1]
private theorem k163_3 : ClosedSkeleton12 w163_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_4 : List Int := [1,-6,1,1,6,-1,-6,-1,-1,-1,6,-1]
private theorem k163_4 : ClosedSkeleton12 w163_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_4 28 (by decide +kernel))
private def w163_5 : List Int := [1,1,1,1,1,1,-6,-1,-1,-1,6,-1]
private theorem k163_5 : ClosedSkeleton12 w163_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_5 28 (by decide +kernel))
private def w163_6 : List Int := [6,6,-1,-6,-6,1,-6,-1,-1,-1,6,-1]
private theorem k163_6 : ClosedSkeleton12 w163_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_7 : List Int := [1,6,1,-6,-1,-6,-6,-1,-1,-1,6,-1]
private theorem k163_7 : ClosedSkeleton12 w163_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_8 : List Int := [6,-1,-6,-6,1,-6,-6,-1,-1,-1,6,-1]
private theorem k163_8 : ClosedSkeleton12 w163_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_9 : List Int := [6,-1,6,6,1,-6,-6,-1,-1,-1,6,-1]
private theorem k163_9 : ClosedSkeleton12 w163_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_10 : List Int := [-1,6,6,1,-6,-6,-6,-1,-1,-1,6,-1]
private theorem k163_10 : ClosedSkeleton12 w163_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_10 28 (by decide +kernel))
private def w163_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-1,-1,-1,6,-1]
private theorem k163_11 : ClosedSkeleton12 w163_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket163 : List (List Int) := [w163_0,w163_1,w163_2,w163_3,w163_4,w163_5,w163_6,w163_7,w163_8,w163_9,w163_10,w163_11]
private theorem cov163 : dfaShardWords suffix163 6 = bucket163 := by decide +kernel
theorem close163 (v : List Int) (hv : v ∈ dfaShardWords suffix163 6) : ClosedSkeleton12 v := by
  rw [cov163] at hv
  simp only [bucket163,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k163_0
  · exact hv.symm ▸ k163_1
  · exact hv.symm ▸ k163_2
  · exact hv.symm ▸ k163_3
  · exact hv.symm ▸ k163_4
  · exact hv.symm ▸ k163_5
  · exact hv.symm ▸ k163_6
  · exact hv.symm ▸ k163_7
  · exact hv.symm ▸ k163_8
  · exact hv.symm ▸ k163_9
  · exact hv.symm ▸ k163_10
  · exact hv.symm ▸ k163_11
#print axioms close163
end AK3.Cost13.Batch
