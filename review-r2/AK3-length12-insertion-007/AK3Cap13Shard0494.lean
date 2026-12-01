import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix494 : List Int := [6,6,-1,-1,-1,-6]
private def w494_0 : List Int := [6,6,-1,-1,-1,-1,6,6,-1,-1,-1,-6]
private theorem k494_0 : ClosedSkeleton12 w494_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_1 : List Int := [-1,6,6,-1,-1,-1,6,6,-1,-1,-1,-6]
private theorem k494_1 : ClosedSkeleton12 w494_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_1 28 (by decide +kernel))
private def w494_2 : List Int := [-6,-1,6,1,-6,-1,6,6,-1,-1,-1,-6]
private theorem k494_2 : ClosedSkeleton12 w494_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_3 : List Int := [6,-1,-6,1,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_3 : ClosedSkeleton12 w494_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_4 : List Int := [6,-1,6,1,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_4 : ClosedSkeleton12 w494_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_5 : List Int := [-1,-1,-1,6,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_5 : ClosedSkeleton12 w494_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w494_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_5 28 (by decide +kernel))
private def w494_6 : List Int := [1,1,1,6,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_6 : ClosedSkeleton12 w494_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_7 : List Int := [-1,6,6,1,1,1,6,6,-1,-1,-1,-6]
private theorem k494_7 : ClosedSkeleton12 w494_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_7 28 (by decide +kernel))
private def w494_8 : List Int := [-6,-6,-6,-6,1,1,6,6,-1,-1,-1,-6]
private theorem k494_8 : ClosedSkeleton12 w494_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_9 : List Int := [-6,1,6,-1,-6,1,6,6,-1,-1,-1,-6]
private theorem k494_9 : ClosedSkeleton12 w494_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 28 (by decide +kernel))
private def w494_10 : List Int := [-6,1,6,1,-6,1,6,6,-1,-1,-1,-6]
private theorem k494_10 : ClosedSkeleton12 w494_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 28 (by decide +kernel))
private def w494_11 : List Int := [6,1,-6,-1,6,1,6,6,-1,-1,-1,-6]
private theorem k494_11 : ClosedSkeleton12 w494_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_12 : List Int := [-1,6,1,-6,-1,6,6,6,-1,-1,-1,-6]
private theorem k494_12 : ClosedSkeleton12 w494_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_12 28 (by decide +kernel))
private def w494_13 : List Int := [-1,6,1,6,-1,6,6,6,-1,-1,-1,-6]
private theorem k494_13 : ClosedSkeleton12 w494_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_14 : List Int := [1,6,-1,-6,1,6,6,6,-1,-1,-1,-6]
private theorem k494_14 : ClosedSkeleton12 w494_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_15 : List Int := [-1,-1,-1,-1,6,6,6,6,-1,-1,-1,-6]
private theorem k494_15 : ClosedSkeleton12 w494_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 28 (by decide +kernel))
private def w494_16 : List Int := [-6,1,1,6,6,6,6,6,-1,-1,-1,-6]
private theorem k494_16 : ClosedSkeleton12 w494_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket494 : List (List Int) := [w494_0,w494_1,w494_2,w494_3,w494_4,w494_5,w494_6,w494_7,w494_8,w494_9,w494_10,w494_11,w494_12,w494_13,w494_14,w494_15,w494_16]
private theorem cov494 : dfaShardWords suffix494 6 = bucket494 := by decide +kernel
theorem close494 (v : List Int) (hv : v ∈ dfaShardWords suffix494 6) : ClosedSkeleton12 v := by
  rw [cov494] at hv
  simp only [bucket494,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k494_0
  · exact hv.symm ▸ k494_1
  · exact hv.symm ▸ k494_2
  · exact hv.symm ▸ k494_3
  · exact hv.symm ▸ k494_4
  · exact hv.symm ▸ k494_5
  · exact hv.symm ▸ k494_6
  · exact hv.symm ▸ k494_7
  · exact hv.symm ▸ k494_8
  · exact hv.symm ▸ k494_9
  · exact hv.symm ▸ k494_10
  · exact hv.symm ▸ k494_11
  · exact hv.symm ▸ k494_12
  · exact hv.symm ▸ k494_13
  · exact hv.symm ▸ k494_14
  · exact hv.symm ▸ k494_15
  · exact hv.symm ▸ k494_16
#print axioms close494
end AK3.Cost13.Batch
