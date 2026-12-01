import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix469 : List Int := [-6,1,1,6,6,1]
private def w469_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,1,1,6,6,1]
private theorem k469_0 : ClosedSkeleton12 w469_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_1 : List Int := [-6,1,6,6,-1,-1,-6,1,1,6,6,1]
private theorem k469_1 : ClosedSkeleton12 w469_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,1,1,6,6,1]
private theorem k469_2 : ClosedSkeleton12 w469_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_2 28 (by decide +kernel))
private def w469_3 : List Int := [1,-6,-6,-1,6,-1,-6,1,1,6,6,1]
private theorem k469_3 : ClosedSkeleton12 w469_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_3 28 (by decide +kernel))
private def w469_4 : List Int := [-1,6,-1,-6,1,1,-6,1,1,6,6,1]
private theorem k469_4 : ClosedSkeleton12 w469_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_4 28 (by decide +kernel))
private def w469_5 : List Int := [1,6,-1,6,1,1,-6,1,1,6,6,1]
private theorem k469_5 : ClosedSkeleton12 w469_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_5 28 (by decide +kernel))
private def w469_6 : List Int := [6,6,-1,-1,-6,1,-6,1,1,6,6,1]
private theorem k469_6 : ClosedSkeleton12 w469_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_7 : List Int := [-1,6,6,-1,-6,1,-6,1,1,6,6,1]
private theorem k469_7 : ClosedSkeleton12 w469_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_8 : List Int := [-6,-1,-1,6,6,1,-6,1,1,6,6,1]
private theorem k469_8 : ClosedSkeleton12 w469_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,1,1,6,6,1]
private theorem k469_9 : ClosedSkeleton12 w469_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_10 : List Int := [-6,-6,-1,6,-1,-6,-6,1,1,6,6,1]
private theorem k469_10 : ClosedSkeleton12 w469_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_10 28 (by decide +kernel))
private def w469_11 : List Int := [6,-1,-6,1,1,-6,-6,1,1,6,6,1]
private theorem k469_11 : ClosedSkeleton12 w469_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w469_11 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w469_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_11 28 (by decide +kernel))
private def w469_12 : List Int := [6,-1,6,1,1,-6,-6,1,1,6,6,1]
private theorem k469_12 : ClosedSkeleton12 w469_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_12 28 (by decide +kernel))
private def w469_13 : List Int := [-1,-1,-1,6,1,-6,-6,1,1,6,6,1]
private theorem k469_13 : ClosedSkeleton12 w469_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_14 : List Int := [1,1,1,6,1,-6,-6,1,1,6,6,1]
private theorem k469_14 : ClosedSkeleton12 w469_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_15 : List Int := [-1,-1,6,1,-6,-6,-6,1,1,6,6,1]
private theorem k469_15 : ClosedSkeleton12 w469_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w469_16 : List Int := [6,1,-6,-6,-6,-6,-6,1,1,6,6,1]
private theorem k469_16 : ClosedSkeleton12 w469_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w469_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w469_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w469_16 28 (by decide +kernel))
def bucket469 : List (List Int) := [w469_0,w469_1,w469_2,w469_3,w469_4,w469_5,w469_6,w469_7,w469_8,w469_9,w469_10,w469_11,w469_12,w469_13,w469_14,w469_15,w469_16]
private theorem cov469 : dfaShardWords suffix469 6 = bucket469 := by decide +kernel
theorem close469 (v : List Int) (hv : v ∈ dfaShardWords suffix469 6) : ClosedSkeleton12 v := by
  rw [cov469] at hv
  simp only [bucket469,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k469_0
  · exact hv.symm ▸ k469_1
  · exact hv.symm ▸ k469_2
  · exact hv.symm ▸ k469_3
  · exact hv.symm ▸ k469_4
  · exact hv.symm ▸ k469_5
  · exact hv.symm ▸ k469_6
  · exact hv.symm ▸ k469_7
  · exact hv.symm ▸ k469_8
  · exact hv.symm ▸ k469_9
  · exact hv.symm ▸ k469_10
  · exact hv.symm ▸ k469_11
  · exact hv.symm ▸ k469_12
  · exact hv.symm ▸ k469_13
  · exact hv.symm ▸ k469_14
  · exact hv.symm ▸ k469_15
  · exact hv.symm ▸ k469_16
#print axioms close469
end AK3.Cost13.Batch
