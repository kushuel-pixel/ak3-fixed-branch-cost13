import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix449 : List Int := [-6,-6,-6,1,6,1]
private def w449_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,-6,1,6,1]
private theorem k449_0 : ClosedSkeleton12 w449_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,-6,1,6,1]
private theorem k449_1 : ClosedSkeleton12 w449_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,-6,1,6,1]
private theorem k449_2 : ClosedSkeleton12 w449_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w449_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w449_2 28 (by decide +kernel))
private def w449_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,-6,1,6,1]
private theorem k449_3 : ClosedSkeleton12 w449_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_3 28 (by decide +kernel))
private def w449_4 : List Int := [6,1,6,-1,6,-1,-6,-6,-6,1,6,1]
private theorem k449_4 : ClosedSkeleton12 w449_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_5 : List Int := [1,6,6,1,1,1,-6,-6,-6,1,6,1]
private theorem k449_5 : ClosedSkeleton12 w449_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_6 : List Int := [-1,-1,6,6,1,1,-6,-6,-6,1,6,1]
private theorem k449_6 : ClosedSkeleton12 w449_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,-6,1,6,1]
private theorem k449_7 : ClosedSkeleton12 w449_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_7 28 (by decide +kernel))
private def w449_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,-6,1,6,1]
private theorem k449_8 : ClosedSkeleton12 w449_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_9 : List Int := [6,1,6,-1,6,1,-6,-6,-6,1,6,1]
private theorem k449_9 : ClosedSkeleton12 w449_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_9 28 (by decide +kernel))
private def w449_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,-6,1,6,1]
private theorem k449_10 : ClosedSkeleton12 w449_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,-6,1,6,1]
private theorem k449_11 : ClosedSkeleton12 w449_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,-6,1,6,1]
private theorem k449_12 : ClosedSkeleton12 w449_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,-6,1,6,1]
private theorem k449_13 : ClosedSkeleton12 w449_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_13 28 (by decide +kernel))
private def w449_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,-6,1,6,1]
private theorem k449_14 : ClosedSkeleton12 w449_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_14 28 (by decide +kernel))
def bucket449 : List (List Int) := [w449_0,w449_1,w449_2,w449_3,w449_4,w449_5,w449_6,w449_7,w449_8,w449_9,w449_10,w449_11,w449_12,w449_13,w449_14]
private theorem cov449 : dfaShardWords suffix449 6 = bucket449 := by decide +kernel
theorem close449 (v : List Int) (hv : v ∈ dfaShardWords suffix449 6) : ClosedSkeleton12 v := by
  rw [cov449] at hv
  simp only [bucket449,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k449_0
  · exact hv.symm ▸ k449_1
  · exact hv.symm ▸ k449_2
  · exact hv.symm ▸ k449_3
  · exact hv.symm ▸ k449_4
  · exact hv.symm ▸ k449_5
  · exact hv.symm ▸ k449_6
  · exact hv.symm ▸ k449_7
  · exact hv.symm ▸ k449_8
  · exact hv.symm ▸ k449_9
  · exact hv.symm ▸ k449_10
  · exact hv.symm ▸ k449_11
  · exact hv.symm ▸ k449_12
  · exact hv.symm ▸ k449_13
  · exact hv.symm ▸ k449_14
#print axioms close449
end AK3.Cost13.Batch
