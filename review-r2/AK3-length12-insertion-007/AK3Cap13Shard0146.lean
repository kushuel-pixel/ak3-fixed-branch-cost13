import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix146 : List Int := [6,1,1,-6,-6,-1]
private def w146_0 : List Int := [-1,6,-1,-6,-1,-1,6,1,1,-6,-6,-1]
private theorem k146_0 : ClosedSkeleton12 w146_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_1 : List Int := [1,6,-1,6,-1,-1,6,1,1,-6,-6,-1]
private theorem k146_1 : ClosedSkeleton12 w146_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_2 : List Int := [-6,-6,-1,-1,-6,-1,6,1,1,-6,-6,-1]
private theorem k146_2 : ClosedSkeleton12 w146_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_2 28 (by decide +kernel))
private def w146_3 : List Int := [1,-6,-6,1,6,-1,6,1,1,-6,-6,-1]
private theorem k146_3 : ClosedSkeleton12 w146_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_4 : List Int := [6,-1,-1,6,6,-1,6,1,1,-6,-6,-1]
private theorem k146_4 : ClosedSkeleton12 w146_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_4 28 (by decide +kernel))
private def w146_5 : List Int := [1,6,1,6,1,1,6,1,1,-6,-6,-1]
private theorem k146_5 : ClosedSkeleton12 w146_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_6 : List Int := [6,1,6,6,1,1,6,1,1,-6,-6,-1]
private theorem k146_6 : ClosedSkeleton12 w146_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 28 (by decide +kernel))
private def w146_7 : List Int := [-1,-6,-6,-1,-6,1,6,1,1,-6,-6,-1]
private theorem k146_7 : ClosedSkeleton12 w146_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_7 28 (by decide +kernel))
private def w146_8 : List Int := [1,-6,-6,-1,6,1,6,1,1,-6,-6,-1]
private theorem k146_8 : ClosedSkeleton12 w146_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_8 28 (by decide +kernel))
private def w146_9 : List Int := [-6,1,6,-1,-1,6,6,1,1,-6,-6,-1]
private theorem k146_9 : ClosedSkeleton12 w146_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_10 : List Int := [6,6,1,6,-1,6,6,1,1,-6,-6,-1]
private theorem k146_10 : ClosedSkeleton12 w146_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w146_10 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w146_10 28 (by decide +kernel))
private def w146_11 : List Int := [-6,1,6,1,1,6,6,1,1,-6,-6,-1]
private theorem k146_11 : ClosedSkeleton12 w146_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w146_11 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w146_11,22) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w146_11 28 (by decide +kernel))
private def w146_12 : List Int := [6,6,1,6,1,6,6,1,1,-6,-6,-1]
private theorem k146_12 : ClosedSkeleton12 w146_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_13 : List Int := [1,1,-6,-1,6,6,6,1,1,-6,-6,-1]
private theorem k146_13 : ClosedSkeleton12 w146_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 28 (by decide +kernel))
def bucket146 : List (List Int) := [w146_0,w146_1,w146_2,w146_3,w146_4,w146_5,w146_6,w146_7,w146_8,w146_9,w146_10,w146_11,w146_12,w146_13]
private theorem cov146 : dfaShardWords suffix146 6 = bucket146 := by decide +kernel
theorem close146 (v : List Int) (hv : v ∈ dfaShardWords suffix146 6) : ClosedSkeleton12 v := by
  rw [cov146] at hv
  simp only [bucket146,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k146_0
  · exact hv.symm ▸ k146_1
  · exact hv.symm ▸ k146_2
  · exact hv.symm ▸ k146_3
  · exact hv.symm ▸ k146_4
  · exact hv.symm ▸ k146_5
  · exact hv.symm ▸ k146_6
  · exact hv.symm ▸ k146_7
  · exact hv.symm ▸ k146_8
  · exact hv.symm ▸ k146_9
  · exact hv.symm ▸ k146_10
  · exact hv.symm ▸ k146_11
  · exact hv.symm ▸ k146_12
  · exact hv.symm ▸ k146_13
#print axioms close146
end AK3.Cost13.Batch
