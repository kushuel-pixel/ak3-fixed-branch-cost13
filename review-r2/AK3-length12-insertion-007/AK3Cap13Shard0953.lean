import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix953 : List Int := [6,6,-1,6,6,6]
private def w953_0 : List Int := [6,1,1,-6,-1,-1,6,6,-1,6,6,6]
private theorem k953_0 : ClosedSkeleton12 w953_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_1 : List Int := [6,1,1,6,-1,-1,6,6,-1,6,6,6]
private theorem k953_1 : ClosedSkeleton12 w953_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w953_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_1 28 (by decide +kernel))
private def w953_2 : List Int := [1,6,-1,-1,-6,-1,6,6,-1,6,6,6]
private theorem k953_2 : ClosedSkeleton12 w953_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_3 : List Int := [-6,1,-6,1,6,-1,6,6,-1,6,6,6]
private theorem k953_3 : ClosedSkeleton12 w953_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_3 28 (by decide +kernel))
private def w953_4 : List Int := [-6,-6,-1,-6,-6,1,6,6,-1,6,6,6]
private theorem k953_4 : ClosedSkeleton12 w953_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_5 : List Int := [-6,-6,-1,6,6,1,6,6,-1,6,6,6]
private theorem k953_5 : ClosedSkeleton12 w953_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w953_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_5 28 (by decide +kernel))
private def w953_6 : List Int := [1,-6,-1,6,-1,6,6,6,-1,6,6,6]
private theorem k953_6 : ClosedSkeleton12 w953_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_7 : List Int := [1,-6,1,6,-1,6,6,6,-1,6,6,6]
private theorem k953_7 : ClosedSkeleton12 w953_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_8 : List Int := [-6,-1,-6,-6,1,6,6,6,-1,6,6,6]
private theorem k953_8 : ClosedSkeleton12 w953_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w953_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w953_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w953_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_8 28 (by decide +kernel))
private def w953_9 : List Int := [-1,6,6,1,6,6,6,6,-1,6,6,6]
private theorem k953_9 : ClosedSkeleton12 w953_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket953 : List (List Int) := [w953_0,w953_1,w953_2,w953_3,w953_4,w953_5,w953_6,w953_7,w953_8,w953_9]
private theorem cov953 : dfaShardWords suffix953 6 = bucket953 := by decide +kernel
theorem close953 (v : List Int) (hv : v ∈ dfaShardWords suffix953 6) : ClosedSkeleton12 v := by
  rw [cov953] at hv
  simp only [bucket953,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k953_0
  · exact hv.symm ▸ k953_1
  · exact hv.symm ▸ k953_2
  · exact hv.symm ▸ k953_3
  · exact hv.symm ▸ k953_4
  · exact hv.symm ▸ k953_5
  · exact hv.symm ▸ k953_6
  · exact hv.symm ▸ k953_7
  · exact hv.symm ▸ k953_8
  · exact hv.symm ▸ k953_9
#print axioms close953
end AK3.Cost13.Batch
