import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix533 : List Int := [6,-1,-6,-6,-1,-6]
private def w533_0 : List Int := [-6,-6,1,-6,-1,-1,6,-1,-6,-6,-1,-6]
private theorem k533_0 : ClosedSkeleton12 w533_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_1 : List Int := [1,1,-6,-1,-6,-1,6,-1,-6,-6,-1,-6]
private theorem k533_1 : ClosedSkeleton12 w533_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_1 28 (by decide +kernel))
private def w533_2 : List Int := [-1,-6,-1,6,6,-1,6,-1,-6,-6,-1,-6]
private theorem k533_2 : ClosedSkeleton12 w533_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_3 : List Int := [6,6,1,-6,1,1,6,-1,-6,-6,-1,-6]
private theorem k533_3 : ClosedSkeleton12 w533_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_4 : List Int := [1,6,1,-6,-6,1,6,-1,-6,-6,-1,-6]
private theorem k533_4 : ClosedSkeleton12 w533_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_5 : List Int := [-1,-1,6,1,6,1,6,-1,-6,-6,-1,-6]
private theorem k533_5 : ClosedSkeleton12 w533_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_6 : List Int := [-1,-1,-6,-6,-1,6,6,-1,-6,-6,-1,-6]
private theorem k533_6 : ClosedSkeleton12 w533_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w533_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_6 28 (by decide +kernel))
private def w533_7 : List Int := [1,-6,-6,1,1,6,6,-1,-6,-6,-1,-6]
private theorem k533_7 : ClosedSkeleton12 w533_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_8 : List Int := [6,-1,-1,6,1,6,6,-1,-6,-6,-1,-6]
private theorem k533_8 : ClosedSkeleton12 w533_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w533_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w533_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w533_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_8 28 (by decide +kernel))
private def w533_9 : List Int := [-6,-1,-6,-1,6,6,6,-1,-6,-6,-1,-6]
private theorem k533_9 : ClosedSkeleton12 w533_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_10 : List Int := [-1,6,1,1,6,6,6,-1,-6,-6,-1,-6]
private theorem k533_10 : ClosedSkeleton12 w533_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w533_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_10 28 (by decide +kernel))
def bucket533 : List (List Int) := [w533_0,w533_1,w533_2,w533_3,w533_4,w533_5,w533_6,w533_7,w533_8,w533_9,w533_10]
private theorem cov533 : dfaShardWords suffix533 6 = bucket533 := by decide +kernel
theorem close533 (v : List Int) (hv : v ∈ dfaShardWords suffix533 6) : ClosedSkeleton12 v := by
  rw [cov533] at hv
  simp only [bucket533,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k533_0
  · exact hv.symm ▸ k533_1
  · exact hv.symm ▸ k533_2
  · exact hv.symm ▸ k533_3
  · exact hv.symm ▸ k533_4
  · exact hv.symm ▸ k533_5
  · exact hv.symm ▸ k533_6
  · exact hv.symm ▸ k533_7
  · exact hv.symm ▸ k533_8
  · exact hv.symm ▸ k533_9
  · exact hv.symm ▸ k533_10
#print axioms close533
end AK3.Cost13.Batch
