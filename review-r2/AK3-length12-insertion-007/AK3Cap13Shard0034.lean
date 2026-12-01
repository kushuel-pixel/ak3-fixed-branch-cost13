import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix34 : List Int := [1,6,-1,-6,-1,-1]
private def w34_0 : List Int := [1,6,1,-6,1,1,1,6,-1,-6,-1,-1]
private theorem k34_0 : ClosedSkeleton12 w34_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_1 : List Int := [-6,-6,1,1,-6,1,1,6,-1,-6,-1,-1]
private theorem k34_1 : ClosedSkeleton12 w34_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w34_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_1 28 (by decide +kernel))
private def w34_2 : List Int := [6,1,1,-6,-6,1,1,6,-1,-6,-1,-1]
private theorem k34_2 : ClosedSkeleton12 w34_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 28 (by decide +kernel))
private def w34_3 : List Int := [-6,-6,1,1,6,1,1,6,-1,-6,-1,-1]
private theorem k34_3 : ClosedSkeleton12 w34_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 28 (by decide +kernel))
private def w34_4 : List Int := [6,1,1,6,6,1,1,6,-1,-6,-1,-1]
private theorem k34_4 : ClosedSkeleton12 w34_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_5 : List Int := [-6,-1,6,-1,-1,6,1,6,-1,-6,-1,-1]
private theorem k34_5 : ClosedSkeleton12 w34_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_6 : List Int := [1,-6,-6,-6,-1,6,1,6,-1,-6,-1,-1]
private theorem k34_6 : ClosedSkeleton12 w34_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w34_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 28 (by decide +kernel))
private def w34_7 : List Int := [1,6,6,6,-1,6,1,6,-1,-6,-1,-1]
private theorem k34_7 : ClosedSkeleton12 w34_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_8 : List Int := [-1,-6,-6,-6,1,6,1,6,-1,-6,-1,-1]
private theorem k34_8 : ClosedSkeleton12 w34_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_9 : List Int := [6,6,-1,6,1,6,1,6,-1,-6,-1,-1]
private theorem k34_9 : ClosedSkeleton12 w34_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_10 : List Int := [-1,6,6,6,1,6,1,6,-1,-6,-1,-1]
private theorem k34_10 : ClosedSkeleton12 w34_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w34_10 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w34_10 28 (by decide +kernel))
private def w34_11 : List Int := [-6,-1,-1,-1,6,6,1,6,-1,-6,-1,-1]
private theorem k34_11 : ClosedSkeleton12 w34_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_12 : List Int := [-6,1,1,1,6,6,1,6,-1,-6,-1,-1]
private theorem k34_12 : ClosedSkeleton12 w34_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_13 : List Int := [1,1,-6,1,6,6,1,6,-1,-6,-1,-1]
private theorem k34_13 : ClosedSkeleton12 w34_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w34_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_13 28 (by decide +kernel))
def bucket34 : List (List Int) := [w34_0,w34_1,w34_2,w34_3,w34_4,w34_5,w34_6,w34_7,w34_8,w34_9,w34_10,w34_11,w34_12,w34_13]
private theorem cov34 : dfaShardWords suffix34 6 = bucket34 := by decide +kernel
theorem close34 (v : List Int) (hv : v ∈ dfaShardWords suffix34 6) : ClosedSkeleton12 v := by
  rw [cov34] at hv
  simp only [bucket34,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k34_0
  · exact hv.symm ▸ k34_1
  · exact hv.symm ▸ k34_2
  · exact hv.symm ▸ k34_3
  · exact hv.symm ▸ k34_4
  · exact hv.symm ▸ k34_5
  · exact hv.symm ▸ k34_6
  · exact hv.symm ▸ k34_7
  · exact hv.symm ▸ k34_8
  · exact hv.symm ▸ k34_9
  · exact hv.symm ▸ k34_10
  · exact hv.symm ▸ k34_11
  · exact hv.symm ▸ k34_12
  · exact hv.symm ▸ k34_13
#print axioms close34
end AK3.Cost13.Batch
