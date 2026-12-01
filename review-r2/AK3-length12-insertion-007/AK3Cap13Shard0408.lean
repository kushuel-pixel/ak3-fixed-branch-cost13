import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix408 : List Int := [-1,-6,-1,-1,6,1]
private def w408_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-6,-1,-1,6,1]
private theorem k408_0 : ClosedSkeleton12 w408_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w408_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-6,-1,-1,6,1]
private theorem k408_1 : ClosedSkeleton12 w408_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w408_1 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w408_1 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_1 28 (by decide +kernel))
private def w408_2 : List Int := [1,6,6,6,-1,-1,-1,-6,-1,-1,6,1]
private theorem k408_2 : ClosedSkeleton12 w408_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w408_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w408_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w408_2 28 (by decide +kernel))
private def w408_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-6,-1,-1,6,1]
private theorem k408_3 : ClosedSkeleton12 w408_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w408_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_3 28 (by decide +kernel))
private def w408_4 : List Int := [6,1,1,1,-6,-1,-1,-6,-1,-1,6,1]
private theorem k408_4 : ClosedSkeleton12 w408_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w408_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-6,-1,-1,6,1]
private theorem k408_5 : ClosedSkeleton12 w408_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_5 28 (by decide +kernel))
private def w408_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-6,-1,-1,6,1]
private theorem k408_6 : ClosedSkeleton12 w408_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_6 28 (by decide +kernel))
private def w408_7 : List Int := [-6,1,1,1,6,-1,-1,-6,-1,-1,6,1]
private theorem k408_7 : ClosedSkeleton12 w408_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w408_8 : List Int := [1,1,-6,1,6,-1,-1,-6,-1,-1,6,1]
private theorem k408_8 : ClosedSkeleton12 w408_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w408_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w408_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w408_8 28 (by decide +kernel))
private def w408_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-6,-1,-1,6,1]
private theorem k408_9 : ClosedSkeleton12 w408_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket408 : List (List Int) := [w408_0,w408_1,w408_2,w408_3,w408_4,w408_5,w408_6,w408_7,w408_8,w408_9]
private theorem cov408 : dfaShardWords suffix408 6 = bucket408 := by decide +kernel
theorem close408 (v : List Int) (hv : v ∈ dfaShardWords suffix408 6) : ClosedSkeleton12 v := by
  rw [cov408] at hv
  simp only [bucket408,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k408_0
  · exact hv.symm ▸ k408_1
  · exact hv.symm ▸ k408_2
  · exact hv.symm ▸ k408_3
  · exact hv.symm ▸ k408_4
  · exact hv.symm ▸ k408_5
  · exact hv.symm ▸ k408_6
  · exact hv.symm ▸ k408_7
  · exact hv.symm ▸ k408_8
  · exact hv.symm ▸ k408_9
#print axioms close408
end AK3.Cost13.Batch
