import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix753 : List Int := [-1,6,6,-1,-1,6]
private def w753_0 : List Int := [-6,-1,-1,6,-1,-1,-1,6,6,-1,-1,6]
private theorem k753_0 : ClosedSkeleton12 w753_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_1 : List Int := [6,1,-6,-1,-6,-1,-1,6,6,-1,-1,6]
private theorem k753_1 : ClosedSkeleton12 w753_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w753_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_1 28 (by decide +kernel))
private def w753_2 : List Int := [6,6,1,-6,-6,-1,-1,6,6,-1,-1,6]
private theorem k753_2 : ClosedSkeleton12 w753_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_3 : List Int := [-1,-6,1,1,6,-1,-1,6,6,-1,-1,6]
private theorem k753_3 : ClosedSkeleton12 w753_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_4 : List Int := [1,6,1,6,-1,-6,-1,6,6,-1,-1,6]
private theorem k753_4 : ClosedSkeleton12 w753_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w753_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_4 28 (by decide +kernel))
private def w753_5 : List Int := [6,1,6,6,-1,-6,-1,6,6,-1,-1,6]
private theorem k753_5 : ClosedSkeleton12 w753_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w753_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_5 28 (by decide +kernel))
private def w753_6 : List Int := [-1,6,-1,-6,1,-6,-1,6,6,-1,-1,6]
private theorem k753_6 : ClosedSkeleton12 w753_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_7 : List Int := [1,6,-1,6,1,-6,-1,6,6,-1,-1,6]
private theorem k753_7 : ClosedSkeleton12 w753_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_8 : List Int := [6,6,-1,-1,-6,-6,-1,6,6,-1,-1,6]
private theorem k753_8 : ClosedSkeleton12 w753_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_9 : List Int := [-1,6,6,-1,-6,-6,-1,6,6,-1,-1,6]
private theorem k753_9 : ClosedSkeleton12 w753_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_10 : List Int := [-6,1,1,1,1,6,-1,6,6,-1,-1,6]
private theorem k753_10 : ClosedSkeleton12 w753_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_11 : List Int := [1,1,-6,1,1,6,-1,6,6,-1,-1,6]
private theorem k753_11 : ClosedSkeleton12 w753_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_11 28 (by decide +kernel))
def bucket753 : List (List Int) := [w753_0,w753_1,w753_2,w753_3,w753_4,w753_5,w753_6,w753_7,w753_8,w753_9,w753_10,w753_11]
private theorem cov753 : dfaShardWords suffix753 6 = bucket753 := by decide +kernel
theorem close753 (v : List Int) (hv : v ∈ dfaShardWords suffix753 6) : ClosedSkeleton12 v := by
  rw [cov753] at hv
  simp only [bucket753,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k753_0
  · exact hv.symm ▸ k753_1
  · exact hv.symm ▸ k753_2
  · exact hv.symm ▸ k753_3
  · exact hv.symm ▸ k753_4
  · exact hv.symm ▸ k753_5
  · exact hv.symm ▸ k753_6
  · exact hv.symm ▸ k753_7
  · exact hv.symm ▸ k753_8
  · exact hv.symm ▸ k753_9
  · exact hv.symm ▸ k753_10
  · exact hv.symm ▸ k753_11
#print axioms close753
end AK3.Cost13.Batch
