import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix510 : List Int := [-1,6,6,-1,-1,-6]
private def w510_0 : List Int := [1,-6,-6,-1,-1,-1,-1,6,6,-1,-1,-6]
private theorem k510_0 : ClosedSkeleton12 w510_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w510_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w510_1 : List Int := [-6,1,-6,1,-6,-1,-1,6,6,-1,-1,-6]
private theorem k510_1 : ClosedSkeleton12 w510_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_1 28 (by decide +kernel))
private def w510_2 : List Int := [-6,-6,1,-6,-6,-1,-1,6,6,-1,-1,-6]
private theorem k510_2 : ClosedSkeleton12 w510_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_3 : List Int := [6,-1,-6,-1,6,-1,-1,6,6,-1,-1,-6]
private theorem k510_3 : ClosedSkeleton12 w510_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_4 : List Int := [6,-1,6,-1,6,-1,-1,6,6,-1,-1,-6]
private theorem k510_4 : ClosedSkeleton12 w510_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,6,6,-1,-1,-6]
private theorem k510_5 : ClosedSkeleton12 w510_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w510_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 28 (by decide +kernel))
private def w510_6 : List Int := [-1,-1,-6,1,1,-6,-1,6,6,-1,-1,-6]
private theorem k510_6 : ClosedSkeleton12 w510_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_7 : List Int := [1,1,1,1,-6,-6,-1,6,6,-1,-1,-6]
private theorem k510_7 : ClosedSkeleton12 w510_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_8 : List Int := [-6,-6,-6,-1,-1,6,-1,6,6,-1,-1,-6]
private theorem k510_8 : ClosedSkeleton12 w510_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_8 28 (by decide +kernel))
private def w510_9 : List Int := [6,6,6,-1,-1,6,-1,6,6,-1,-1,-6]
private theorem k510_9 : ClosedSkeleton12 w510_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_9 28 (by decide +kernel))
private def w510_10 : List Int := [-6,-1,-6,-6,-1,6,-1,6,6,-1,-1,-6]
private theorem k510_10 : ClosedSkeleton12 w510_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_10 28 (by decide +kernel))
private def w510_11 : List Int := [-1,-6,1,6,1,6,-1,6,6,-1,-1,-6]
private theorem k510_11 : ClosedSkeleton12 w510_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_12 : List Int := [1,6,6,-1,6,6,-1,6,6,-1,-1,-6]
private theorem k510_12 : ClosedSkeleton12 w510_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_13 : List Int := [1,6,6,1,6,6,-1,6,6,-1,-1,-6]
private theorem k510_13 : ClosedSkeleton12 w510_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_14 : List Int := [-1,-1,6,6,6,6,-1,6,6,-1,-1,-6]
private theorem k510_14 : ClosedSkeleton12 w510_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_14 28 (by decide +kernel))
def bucket510 : List (List Int) := [w510_0,w510_1,w510_2,w510_3,w510_4,w510_5,w510_6,w510_7,w510_8,w510_9,w510_10,w510_11,w510_12,w510_13,w510_14]
private theorem cov510 : dfaShardWords suffix510 6 = bucket510 := by decide +kernel
theorem close510 (v : List Int) (hv : v ∈ dfaShardWords suffix510 6) : ClosedSkeleton12 v := by
  rw [cov510] at hv
  simp only [bucket510,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k510_0
  · exact hv.symm ▸ k510_1
  · exact hv.symm ▸ k510_2
  · exact hv.symm ▸ k510_3
  · exact hv.symm ▸ k510_4
  · exact hv.symm ▸ k510_5
  · exact hv.symm ▸ k510_6
  · exact hv.symm ▸ k510_7
  · exact hv.symm ▸ k510_8
  · exact hv.symm ▸ k510_9
  · exact hv.symm ▸ k510_10
  · exact hv.symm ▸ k510_11
  · exact hv.symm ▸ k510_12
  · exact hv.symm ▸ k510_13
  · exact hv.symm ▸ k510_14
#print axioms close510
end AK3.Cost13.Batch
