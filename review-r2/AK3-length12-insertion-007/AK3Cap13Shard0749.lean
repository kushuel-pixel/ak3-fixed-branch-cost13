import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix749 : List Int := [6,-1,6,-1,-1,6]
private def w749_0 : List Int := [1,-6,-1,-6,-1,-1,6,-1,6,-1,-1,6]
private theorem k749_0 : ClosedSkeleton12 w749_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_1 : List Int := [1,-6,1,-6,-1,-1,6,-1,6,-1,-1,6]
private theorem k749_1 : ClosedSkeleton12 w749_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_1 28 (by decide +kernel))
private def w749_2 : List Int := [-1,-6,-6,-1,6,-1,6,-1,6,-1,-1,6]
private theorem k749_2 : ClosedSkeleton12 w749_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_3 : List Int := [-1,6,-1,6,1,1,6,-1,6,-1,-1,6]
private theorem k749_3 : ClosedSkeleton12 w749_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_4 : List Int := [1,6,6,-1,-6,1,6,-1,6,-1,-1,6]
private theorem k749_4 : ClosedSkeleton12 w749_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_5 : List Int := [1,6,6,1,-6,1,6,-1,6,-1,-1,6]
private theorem k749_5 : ClosedSkeleton12 w749_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_5 28 (by decide +kernel))
private def w749_6 : List Int := [1,1,1,1,6,1,6,-1,6,-1,-1,6]
private theorem k749_6 : ClosedSkeleton12 w749_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w749_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w749_7 : List Int := [-6,-6,-1,-6,-1,6,6,-1,6,-1,-1,6]
private theorem k749_7 : ClosedSkeleton12 w749_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_8 : List Int := [-6,-6,-1,6,-1,6,6,-1,6,-1,-1,6]
private theorem k749_8 : ClosedSkeleton12 w749_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_9 : List Int := [6,-1,-6,1,1,6,6,-1,6,-1,-1,6]
private theorem k749_9 : ClosedSkeleton12 w749_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w749_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_9 28 (by decide +kernel))
private def w749_10 : List Int := [6,-1,6,1,1,6,6,-1,6,-1,-1,6]
private theorem k749_10 : ClosedSkeleton12 w749_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_11 : List Int := [-1,-1,-1,6,1,6,6,-1,6,-1,-1,6]
private theorem k749_11 : ClosedSkeleton12 w749_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_12 : List Int := [1,1,1,6,1,6,6,-1,6,-1,-1,6]
private theorem k749_12 : ClosedSkeleton12 w749_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w749_12 28 gates3 roots3) links3 (by decide +kernel)))
private def w749_13 : List Int := [1,6,1,6,6,6,6,-1,6,-1,-1,6]
private theorem k749_13 : ClosedSkeleton12 w749_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_14 : List Int := [6,1,6,6,6,6,6,-1,6,-1,-1,6]
private theorem k749_14 : ClosedSkeleton12 w749_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket749 : List (List Int) := [w749_0,w749_1,w749_2,w749_3,w749_4,w749_5,w749_6,w749_7,w749_8,w749_9,w749_10,w749_11,w749_12,w749_13,w749_14]
private theorem cov749 : dfaShardWords suffix749 6 = bucket749 := by decide +kernel
theorem close749 (v : List Int) (hv : v ∈ dfaShardWords suffix749 6) : ClosedSkeleton12 v := by
  rw [cov749] at hv
  simp only [bucket749,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k749_0
  · exact hv.symm ▸ k749_1
  · exact hv.symm ▸ k749_2
  · exact hv.symm ▸ k749_3
  · exact hv.symm ▸ k749_4
  · exact hv.symm ▸ k749_5
  · exact hv.symm ▸ k749_6
  · exact hv.symm ▸ k749_7
  · exact hv.symm ▸ k749_8
  · exact hv.symm ▸ k749_9
  · exact hv.symm ▸ k749_10
  · exact hv.symm ▸ k749_11
  · exact hv.symm ▸ k749_12
  · exact hv.symm ▸ k749_13
  · exact hv.symm ▸ k749_14
#print axioms close749
end AK3.Cost13.Batch
