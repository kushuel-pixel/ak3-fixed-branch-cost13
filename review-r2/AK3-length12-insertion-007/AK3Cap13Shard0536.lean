import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix536 : List Int := [6,1,-6,-6,-1,-6]
private def w536_0 : List Int := [-6,-1,6,-1,-1,-1,6,1,-6,-6,-1,-6]
private theorem k536_0 : ClosedSkeleton12 w536_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_1 : List Int := [1,-6,-6,-6,-1,-1,6,1,-6,-6,-1,-6]
private theorem k536_1 : ClosedSkeleton12 w536_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_2 : List Int := [1,6,6,6,-1,-1,6,1,-6,-6,-1,-6]
private theorem k536_2 : ClosedSkeleton12 w536_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_3 : List Int := [6,-1,-1,-1,-6,-1,6,1,-6,-6,-1,-6]
private theorem k536_3 : ClosedSkeleton12 w536_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_3 28 (by decide +kernel))
private def w536_4 : List Int := [6,1,1,1,-6,-1,6,1,-6,-6,-1,-6]
private theorem k536_4 : ClosedSkeleton12 w536_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_5 : List Int := [-1,-6,1,-6,-6,-1,6,1,-6,-6,-1,-6]
private theorem k536_5 : ClosedSkeleton12 w536_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_6 : List Int := [-6,-1,-1,-1,6,-1,6,1,-6,-6,-1,-6]
private theorem k536_6 : ClosedSkeleton12 w536_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_7 : List Int := [-6,1,1,1,6,-1,6,1,-6,-6,-1,-6]
private theorem k536_7 : ClosedSkeleton12 w536_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w536_7 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_7 28 (by decide +kernel))
private def w536_8 : List Int := [1,1,-6,1,6,-1,6,1,-6,-6,-1,-6]
private theorem k536_8 : ClosedSkeleton12 w536_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_9 : List Int := [-6,-1,6,1,1,1,6,1,-6,-6,-1,-6]
private theorem k536_9 : ClosedSkeleton12 w536_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_10 : List Int := [1,-6,-1,-6,-6,1,6,1,-6,-6,-1,-6]
private theorem k536_10 : ClosedSkeleton12 w536_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_10 28 (by decide +kernel))
private def w536_11 : List Int := [1,-6,1,-6,-6,1,6,1,-6,-6,-1,-6]
private theorem k536_11 : ClosedSkeleton12 w536_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_12 : List Int := [-1,-1,-6,-1,6,1,6,1,-6,-6,-1,-6]
private theorem k536_12 : ClosedSkeleton12 w536_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_12 28 (by decide +kernel))
private def w536_13 : List Int := [-1,-1,-6,1,6,1,6,1,-6,-6,-1,-6]
private theorem k536_13 : ClosedSkeleton12 w536_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_13 28 (by decide +kernel))
private def w536_14 : List Int := [-6,-6,-6,-6,-1,6,6,1,-6,-6,-1,-6]
private theorem k536_14 : ClosedSkeleton12 w536_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket536 : List (List Int) := [w536_0,w536_1,w536_2,w536_3,w536_4,w536_5,w536_6,w536_7,w536_8,w536_9,w536_10,w536_11,w536_12,w536_13,w536_14]
private theorem cov536 : dfaShardWords suffix536 6 = bucket536 := by decide +kernel
theorem close536 (v : List Int) (hv : v ∈ dfaShardWords suffix536 6) : ClosedSkeleton12 v := by
  rw [cov536] at hv
  simp only [bucket536,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k536_0
  · exact hv.symm ▸ k536_1
  · exact hv.symm ▸ k536_2
  · exact hv.symm ▸ k536_3
  · exact hv.symm ▸ k536_4
  · exact hv.symm ▸ k536_5
  · exact hv.symm ▸ k536_6
  · exact hv.symm ▸ k536_7
  · exact hv.symm ▸ k536_8
  · exact hv.symm ▸ k536_9
  · exact hv.symm ▸ k536_10
  · exact hv.symm ▸ k536_11
  · exact hv.symm ▸ k536_12
  · exact hv.symm ▸ k536_13
  · exact hv.symm ▸ k536_14
#print axioms close536
end AK3.Cost13.Batch
