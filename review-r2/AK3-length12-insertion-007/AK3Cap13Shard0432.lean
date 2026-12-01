import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix432 : List Int := [1,1,1,1,6,1]
private def w432_0 : List Int := [-1,-1,-6,1,1,1,1,1,1,1,6,1]
private theorem k432_0 : ClosedSkeleton12 w432_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_1 : List Int := [1,1,1,1,-6,1,1,1,1,1,6,1]
private theorem k432_1 : ClosedSkeleton12 w432_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_2 : List Int := [-1,-6,-6,-6,-1,-6,1,1,1,1,6,1]
private theorem k432_2 : ClosedSkeleton12 w432_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_3 : List Int := [6,6,-1,6,-1,-6,1,1,1,1,6,1]
private theorem k432_3 : ClosedSkeleton12 w432_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w432_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_3 28 (by decide +kernel))
private def w432_4 : List Int := [-1,6,6,6,-1,-6,1,1,1,1,6,1]
private theorem k432_4 : ClosedSkeleton12 w432_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_5 : List Int := [-6,-1,6,1,1,-6,1,1,1,1,6,1]
private theorem k432_5 : ClosedSkeleton12 w432_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w432_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w432_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w432_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_5 28 (by decide +kernel))
private def w432_6 : List Int := [1,-6,-1,-6,-6,-6,1,1,1,1,6,1]
private theorem k432_6 : ClosedSkeleton12 w432_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_7 : List Int := [1,-6,1,-6,-6,-6,1,1,1,1,6,1]
private theorem k432_7 : ClosedSkeleton12 w432_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_8 : List Int := [1,6,-1,-1,-1,6,1,1,1,1,6,1]
private theorem k432_8 : ClosedSkeleton12 w432_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_9 : List Int := [-6,-6,1,6,-1,6,1,1,1,1,6,1]
private theorem k432_9 : ClosedSkeleton12 w432_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_10 : List Int := [1,6,1,1,1,6,1,1,1,1,6,1]
private theorem k432_10 : ClosedSkeleton12 w432_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_11 : List Int := [6,1,6,1,1,6,1,1,1,1,6,1]
private theorem k432_11 : ClosedSkeleton12 w432_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_12 : List Int := [-6,-6,-6,1,6,6,1,1,1,1,6,1]
private theorem k432_12 : ClosedSkeleton12 w432_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 28 (by decide +kernel))
private def w432_13 : List Int := [6,6,6,1,6,6,1,1,1,1,6,1]
private theorem k432_13 : ClosedSkeleton12 w432_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_14 : List Int := [1,-6,-1,6,6,6,1,1,1,1,6,1]
private theorem k432_14 : ClosedSkeleton12 w432_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_14 28 (by decide +kernel))
private def w432_15 : List Int := [1,-6,1,6,6,6,1,1,1,1,6,1]
private theorem k432_15 : ClosedSkeleton12 w432_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket432 : List (List Int) := [w432_0,w432_1,w432_2,w432_3,w432_4,w432_5,w432_6,w432_7,w432_8,w432_9,w432_10,w432_11,w432_12,w432_13,w432_14,w432_15]
private theorem cov432 : dfaShardWords suffix432 6 = bucket432 := by decide +kernel
theorem close432 (v : List Int) (hv : v ∈ dfaShardWords suffix432 6) : ClosedSkeleton12 v := by
  rw [cov432] at hv
  simp only [bucket432,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k432_0
  · exact hv.symm ▸ k432_1
  · exact hv.symm ▸ k432_2
  · exact hv.symm ▸ k432_3
  · exact hv.symm ▸ k432_4
  · exact hv.symm ▸ k432_5
  · exact hv.symm ▸ k432_6
  · exact hv.symm ▸ k432_7
  · exact hv.symm ▸ k432_8
  · exact hv.symm ▸ k432_9
  · exact hv.symm ▸ k432_10
  · exact hv.symm ▸ k432_11
  · exact hv.symm ▸ k432_12
  · exact hv.symm ▸ k432_13
  · exact hv.symm ▸ k432_14
  · exact hv.symm ▸ k432_15
#print axioms close432
end AK3.Cost13.Batch
