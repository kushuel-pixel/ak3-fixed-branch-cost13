import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix959 : List Int := [-6,-6,1,6,6,6]
private def w959_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,1,6,6,6]
private theorem k959_0 : ClosedSkeleton12 w959_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,1,6,6,6]
private theorem k959_1 : ClosedSkeleton12 w959_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,1,6,6,6]
private theorem k959_2 : ClosedSkeleton12 w959_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 28 (by decide +kernel))
private def w959_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,1,6,6,6]
private theorem k959_3 : ClosedSkeleton12 w959_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_4 : List Int := [6,1,6,-1,6,-1,-6,-6,1,6,6,6]
private theorem k959_4 : ClosedSkeleton12 w959_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_5 : List Int := [1,6,6,1,1,1,-6,-6,1,6,6,6]
private theorem k959_5 : ClosedSkeleton12 w959_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_5 28 (by decide +kernel))
private def w959_6 : List Int := [-1,-1,6,6,1,1,-6,-6,1,6,6,6]
private theorem k959_6 : ClosedSkeleton12 w959_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,1,6,6,6]
private theorem k959_7 : ClosedSkeleton12 w959_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_7 28 (by decide +kernel))
private def w959_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,1,6,6,6]
private theorem k959_8 : ClosedSkeleton12 w959_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_8 28 (by decide +kernel))
private def w959_9 : List Int := [6,1,6,-1,6,1,-6,-6,1,6,6,6]
private theorem k959_9 : ClosedSkeleton12 w959_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,1,6,6,6]
private theorem k959_10 : ClosedSkeleton12 w959_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,1,6,6,6]
private theorem k959_11 : ClosedSkeleton12 w959_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,1,6,6,6]
private theorem k959_12 : ClosedSkeleton12 w959_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_12 28 (by decide +kernel))
private def w959_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,1,6,6,6]
private theorem k959_13 : ClosedSkeleton12 w959_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w959_13 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w959_13 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w959_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_13 28 (by decide +kernel))
private def w959_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,1,6,6,6]
private theorem k959_14 : ClosedSkeleton12 w959_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket959 : List (List Int) := [w959_0,w959_1,w959_2,w959_3,w959_4,w959_5,w959_6,w959_7,w959_8,w959_9,w959_10,w959_11,w959_12,w959_13,w959_14]
private theorem cov959 : dfaShardWords suffix959 6 = bucket959 := by decide +kernel
theorem close959 (v : List Int) (hv : v ∈ dfaShardWords suffix959 6) : ClosedSkeleton12 v := by
  rw [cov959] at hv
  simp only [bucket959,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k959_0
  · exact hv.symm ▸ k959_1
  · exact hv.symm ▸ k959_2
  · exact hv.symm ▸ k959_3
  · exact hv.symm ▸ k959_4
  · exact hv.symm ▸ k959_5
  · exact hv.symm ▸ k959_6
  · exact hv.symm ▸ k959_7
  · exact hv.symm ▸ k959_8
  · exact hv.symm ▸ k959_9
  · exact hv.symm ▸ k959_10
  · exact hv.symm ▸ k959_11
  · exact hv.symm ▸ k959_12
  · exact hv.symm ▸ k959_13
  · exact hv.symm ▸ k959_14
#print axioms close959
end AK3.Cost13.Batch
