import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix496 : List Int := [-6,-1,-6,-1,-1,-6]
private def w496_0 : List Int := [-1,-1,-6,-1,-1,-1,-6,-1,-6,-1,-1,-6]
private theorem k496_0 : ClosedSkeleton12 w496_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_0 28 (by decide +kernel))
private def w496_1 : List Int := [1,1,1,1,-6,-1,-6,-1,-6,-1,-1,-6]
private theorem k496_1 : ClosedSkeleton12 w496_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w496_2 : List Int := [-1,-1,-6,1,1,1,-6,-1,-6,-1,-1,-6]
private theorem k496_2 : ClosedSkeleton12 w496_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 28 (by decide +kernel))
private def w496_3 : List Int := [1,1,1,1,-6,1,-6,-1,-6,-1,-1,-6]
private theorem k496_3 : ClosedSkeleton12 w496_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_3 28 (by decide +kernel))
private def w496_4 : List Int := [-1,-6,-6,-6,-1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_4 : ClosedSkeleton12 w496_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w496_5 : List Int := [6,6,-1,6,-1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_5 : ClosedSkeleton12 w496_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w496_6 : List Int := [-1,6,6,6,-1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_6 : ClosedSkeleton12 w496_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 28 (by decide +kernel))
private def w496_7 : List Int := [-6,-1,6,1,1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_7 : ClosedSkeleton12 w496_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w496_7 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_7 28 (by decide +kernel))
private def w496_8 : List Int := [1,-6,-1,-6,-6,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_8 : ClosedSkeleton12 w496_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 28 (by decide +kernel))
private def w496_9 : List Int := [1,-6,1,-6,-6,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_9 : ClosedSkeleton12 w496_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket496 : List (List Int) := [w496_0,w496_1,w496_2,w496_3,w496_4,w496_5,w496_6,w496_7,w496_8,w496_9]
private theorem cov496 : dfaShardWords suffix496 6 = bucket496 := by decide +kernel
theorem close496 (v : List Int) (hv : v ∈ dfaShardWords suffix496 6) : ClosedSkeleton12 v := by
  rw [cov496] at hv
  simp only [bucket496,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k496_0
  · exact hv.symm ▸ k496_1
  · exact hv.symm ▸ k496_2
  · exact hv.symm ▸ k496_3
  · exact hv.symm ▸ k496_4
  · exact hv.symm ▸ k496_5
  · exact hv.symm ▸ k496_6
  · exact hv.symm ▸ k496_7
  · exact hv.symm ▸ k496_8
  · exact hv.symm ▸ k496_9
#print axioms close496
end AK3.Cost13.Batch
