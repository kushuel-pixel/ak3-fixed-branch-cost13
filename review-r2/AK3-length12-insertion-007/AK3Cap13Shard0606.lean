import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix606 : List Int := [-1,-6,1,-6,1,-6]
private def w606_0 : List Int := [-6,-6,1,-6,-1,-1,-1,-6,1,-6,1,-6]
private theorem k606_0 : ClosedSkeleton12 w606_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_0 28 (by decide +kernel))
private def w606_1 : List Int := [1,1,-6,-1,-6,-1,-1,-6,1,-6,1,-6]
private theorem k606_1 : ClosedSkeleton12 w606_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_2 : List Int := [-1,-6,-1,6,6,-1,-1,-6,1,-6,1,-6]
private theorem k606_2 : ClosedSkeleton12 w606_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_3 : List Int := [-6,1,1,-6,-1,-6,-1,-6,1,-6,1,-6]
private theorem k606_3 : ClosedSkeleton12 w606_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w606_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 28 (by decide +kernel))
private def w606_4 : List Int := [1,1,-6,-6,-1,-6,-1,-6,1,-6,1,-6]
private theorem k606_4 : ClosedSkeleton12 w606_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_5 : List Int := [-1,-6,-6,1,1,-6,-1,-6,1,-6,1,-6]
private theorem k606_5 : ClosedSkeleton12 w606_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_6 : List Int := [1,6,1,1,-6,-6,-1,-6,1,-6,1,-6]
private theorem k606_6 : ClosedSkeleton12 w606_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w606_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w606_7 : List Int := [6,1,6,1,-6,-6,-1,-6,1,-6,1,-6]
private theorem k606_7 : ClosedSkeleton12 w606_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_7 28 (by decide +kernel))
private def w606_8 : List Int := [-1,-1,-6,-6,-1,6,-1,-6,1,-6,1,-6]
private theorem k606_8 : ClosedSkeleton12 w606_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_9 : List Int := [1,-6,-6,1,1,6,-1,-6,1,-6,1,-6]
private theorem k606_9 : ClosedSkeleton12 w606_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w606_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_9 28 (by decide +kernel))
private def w606_10 : List Int := [6,-1,-1,6,1,6,-1,-6,1,-6,1,-6]
private theorem k606_10 : ClosedSkeleton12 w606_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_11 : List Int := [-6,-1,-6,-1,6,6,-1,-6,1,-6,1,-6]
private theorem k606_11 : ClosedSkeleton12 w606_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_12 : List Int := [-1,6,1,1,6,6,-1,-6,1,-6,1,-6]
private theorem k606_12 : ClosedSkeleton12 w606_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket606 : List (List Int) := [w606_0,w606_1,w606_2,w606_3,w606_4,w606_5,w606_6,w606_7,w606_8,w606_9,w606_10,w606_11,w606_12]
private theorem cov606 : dfaShardWords suffix606 6 = bucket606 := by decide +kernel
theorem close606 (v : List Int) (hv : v ∈ dfaShardWords suffix606 6) : ClosedSkeleton12 v := by
  rw [cov606] at hv
  simp only [bucket606,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k606_0
  · exact hv.symm ▸ k606_1
  · exact hv.symm ▸ k606_2
  · exact hv.symm ▸ k606_3
  · exact hv.symm ▸ k606_4
  · exact hv.symm ▸ k606_5
  · exact hv.symm ▸ k606_6
  · exact hv.symm ▸ k606_7
  · exact hv.symm ▸ k606_8
  · exact hv.symm ▸ k606_9
  · exact hv.symm ▸ k606_10
  · exact hv.symm ▸ k606_11
  · exact hv.symm ▸ k606_12
#print axioms close606
end AK3.Cost13.Batch
