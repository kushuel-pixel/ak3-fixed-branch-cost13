import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix564 : List Int := [-1,6,6,6,-1,-6]
private def w564_0 : List Int := [-1,6,1,-6,-1,-1,-1,6,6,6,-1,-6]
private theorem k564_0 : ClosedSkeleton12 w564_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_0 28 (by decide +kernel))
private def w564_1 : List Int := [-1,6,1,6,-1,-1,-1,6,6,6,-1,-6]
private theorem k564_1 : ClosedSkeleton12 w564_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_2 : List Int := [6,6,1,1,-6,-1,-1,6,6,6,-1,-6]
private theorem k564_2 : ClosedSkeleton12 w564_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_2 28 (by decide +kernel))
private def w564_3 : List Int := [-1,-1,-1,-1,6,-1,-1,6,6,6,-1,-6]
private theorem k564_3 : ClosedSkeleton12 w564_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_4 : List Int := [-6,1,1,6,6,-1,-1,6,6,6,-1,-6]
private theorem k564_4 : ClosedSkeleton12 w564_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w564_4 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_4 28 (by decide +kernel))
private def w564_5 : List Int := [6,1,6,-1,-1,-6,-1,6,6,6,-1,-6]
private theorem k564_5 : ClosedSkeleton12 w564_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_5 28 (by decide +kernel))
private def w564_6 : List Int := [-6,-6,1,6,1,-6,-1,6,6,6,-1,-6]
private theorem k564_6 : ClosedSkeleton12 w564_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_7 : List Int := [-1,6,-1,-6,-6,-6,-1,6,6,6,-1,-6]
private theorem k564_7 : ClosedSkeleton12 w564_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_8 : List Int := [6,1,-6,-1,-1,6,-1,6,6,6,-1,-6]
private theorem k564_8 : ClosedSkeleton12 w564_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_8 28 (by decide +kernel))
private def w564_9 : List Int := [6,6,1,-6,-1,6,-1,6,6,6,-1,-6]
private theorem k564_9 : ClosedSkeleton12 w564_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w564_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w564_9 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w564_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_9 28 (by decide +kernel))
private def w564_10 : List Int := [-6,1,-6,1,1,6,-1,6,6,6,-1,-6]
private theorem k564_10 : ClosedSkeleton12 w564_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_11 : List Int := [-6,-6,1,-6,1,6,-1,6,6,6,-1,-6]
private theorem k564_11 : ClosedSkeleton12 w564_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w564_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w564_11 28 (by decide +kernel))
private def w564_12 : List Int := [-1,-1,6,-1,6,6,-1,6,6,6,-1,-6]
private theorem k564_12 : ClosedSkeleton12 w564_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w564_13 : List Int := [-1,6,-1,6,6,6,-1,6,6,6,-1,-6]
private theorem k564_13 : ClosedSkeleton12 w564_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket564 : List (List Int) := [w564_0,w564_1,w564_2,w564_3,w564_4,w564_5,w564_6,w564_7,w564_8,w564_9,w564_10,w564_11,w564_12,w564_13]
private theorem cov564 : dfaShardWords suffix564 6 = bucket564 := by decide +kernel
theorem close564 (v : List Int) (hv : v ∈ dfaShardWords suffix564 6) : ClosedSkeleton12 v := by
  rw [cov564] at hv
  simp only [bucket564,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k564_0
  · exact hv.symm ▸ k564_1
  · exact hv.symm ▸ k564_2
  · exact hv.symm ▸ k564_3
  · exact hv.symm ▸ k564_4
  · exact hv.symm ▸ k564_5
  · exact hv.symm ▸ k564_6
  · exact hv.symm ▸ k564_7
  · exact hv.symm ▸ k564_8
  · exact hv.symm ▸ k564_9
  · exact hv.symm ▸ k564_10
  · exact hv.symm ▸ k564_11
  · exact hv.symm ▸ k564_12
  · exact hv.symm ▸ k564_13
#print axioms close564
end AK3.Cost13.Batch
