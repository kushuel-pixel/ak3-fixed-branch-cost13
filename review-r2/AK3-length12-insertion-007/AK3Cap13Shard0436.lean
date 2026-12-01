import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix436 : List Int := [1,-6,1,1,6,1]
private def w436_0 : List Int := [1,-6,-6,-6,1,1,1,-6,1,1,6,1]
private theorem k436_0 : ClosedSkeleton12 w436_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_1 : List Int := [1,6,6,6,1,1,1,-6,1,1,6,1]
private theorem k436_1 : ClosedSkeleton12 w436_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_2 : List Int := [-6,-6,-1,-1,-1,-6,1,-6,1,1,6,1]
private theorem k436_2 : ClosedSkeleton12 w436_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_3 : List Int := [-6,-6,1,1,1,-6,1,-6,1,1,6,1]
private theorem k436_3 : ClosedSkeleton12 w436_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_4 : List Int := [6,1,1,-6,1,-6,1,-6,1,1,6,1]
private theorem k436_4 : ClosedSkeleton12 w436_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w436_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_4 28 (by decide +kernel))
private def w436_5 : List Int := [6,1,1,6,1,-6,1,-6,1,1,6,1]
private theorem k436_5 : ClosedSkeleton12 w436_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_6 : List Int := [-1,-6,-1,-1,-6,-6,1,-6,1,1,6,1]
private theorem k436_6 : ClosedSkeleton12 w436_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w436_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w436_6 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w436_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_6 28 (by decide +kernel))
private def w436_7 : List Int := [-1,-1,-1,-6,-6,-6,1,-6,1,1,6,1]
private theorem k436_7 : ClosedSkeleton12 w436_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w436_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_7 28 (by decide +kernel))
private def w436_8 : List Int := [1,1,1,-6,-6,-6,1,-6,1,1,6,1]
private theorem k436_8 : ClosedSkeleton12 w436_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_9 : List Int := [6,6,-1,-1,-1,6,1,-6,1,1,6,1]
private theorem k436_9 : ClosedSkeleton12 w436_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 28 (by decide +kernel))
private def w436_10 : List Int := [-1,6,6,-1,-1,6,1,-6,1,1,6,1]
private theorem k436_10 : ClosedSkeleton12 w436_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_11 : List Int := [6,6,1,1,1,6,1,-6,1,1,6,1]
private theorem k436_11 : ClosedSkeleton12 w436_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_12 : List Int := [1,1,6,6,1,6,1,-6,1,1,6,1]
private theorem k436_12 : ClosedSkeleton12 w436_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_12 28 (by decide +kernel))
private def w436_13 : List Int := [6,-1,-6,1,6,6,1,-6,1,1,6,1]
private theorem k436_13 : ClosedSkeleton12 w436_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_14 : List Int := [6,-1,6,1,6,6,1,-6,1,1,6,1]
private theorem k436_14 : ClosedSkeleton12 w436_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_15 : List Int := [-1,-1,-1,6,6,6,1,-6,1,1,6,1]
private theorem k436_15 : ClosedSkeleton12 w436_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 28 (by decide +kernel))
private def w436_16 : List Int := [1,1,1,6,6,6,1,-6,1,1,6,1]
private theorem k436_16 : ClosedSkeleton12 w436_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket436 : List (List Int) := [w436_0,w436_1,w436_2,w436_3,w436_4,w436_5,w436_6,w436_7,w436_8,w436_9,w436_10,w436_11,w436_12,w436_13,w436_14,w436_15,w436_16]
private theorem cov436 : dfaShardWords suffix436 6 = bucket436 := by decide +kernel
theorem close436 (v : List Int) (hv : v ∈ dfaShardWords suffix436 6) : ClosedSkeleton12 v := by
  rw [cov436] at hv
  simp only [bucket436,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k436_0
  · exact hv.symm ▸ k436_1
  · exact hv.symm ▸ k436_2
  · exact hv.symm ▸ k436_3
  · exact hv.symm ▸ k436_4
  · exact hv.symm ▸ k436_5
  · exact hv.symm ▸ k436_6
  · exact hv.symm ▸ k436_7
  · exact hv.symm ▸ k436_8
  · exact hv.symm ▸ k436_9
  · exact hv.symm ▸ k436_10
  · exact hv.symm ▸ k436_11
  · exact hv.symm ▸ k436_12
  · exact hv.symm ▸ k436_13
  · exact hv.symm ▸ k436_14
  · exact hv.symm ▸ k436_15
  · exact hv.symm ▸ k436_16
#print axioms close436
end AK3.Cost13.Batch
