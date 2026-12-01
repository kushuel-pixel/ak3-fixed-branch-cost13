import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix653 : List Int := [-6,-6,-1,-1,-6,-6]
private def w653_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-6,-1,-1,-6,-6]
private theorem k653_0 : ClosedSkeleton12 w653_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_0 28 (by decide +kernel))
private def w653_1 : List Int := [1,6,1,-6,-6,-1,-6,-6,-1,-1,-6,-6]
private theorem k653_1 : ClosedSkeleton12 w653_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_2 : List Int := [-1,-1,6,1,6,-1,-6,-6,-1,-1,-6,-6]
private theorem k653_2 : ClosedSkeleton12 w653_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w653_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 28 (by decide +kernel))
private def w653_3 : List Int := [-6,1,-6,1,1,1,-6,-6,-1,-1,-6,-6]
private theorem k653_3 : ClosedSkeleton12 w653_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_4 : List Int := [-6,-6,1,-6,1,1,-6,-6,-1,-1,-6,-6]
private theorem k653_4 : ClosedSkeleton12 w653_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_5 : List Int := [1,1,6,-1,-6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_5 : ClosedSkeleton12 w653_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_6 : List Int := [1,6,-1,-6,-6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_6 : ClosedSkeleton12 w653_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w653_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 28 (by decide +kernel))
private def w653_7 : List Int := [-1,-1,6,-1,6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_7 : ClosedSkeleton12 w653_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_7 28 (by decide +kernel))
private def w653_8 : List Int := [-1,6,-1,6,6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_8 : ClosedSkeleton12 w653_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_9 : List Int := [1,1,6,6,-1,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_9 : ClosedSkeleton12 w653_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_10 : List Int := [-1,6,6,1,1,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_10 : ClosedSkeleton12 w653_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w653_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_10 28 (by decide +kernel))
private def w653_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_11 : ClosedSkeleton12 w653_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_11 28 (by decide +kernel))
private def w653_12 : List Int := [-6,1,6,-1,-6,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_12 : ClosedSkeleton12 w653_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_13 : List Int := [-6,1,6,1,-6,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_13 : ClosedSkeleton12 w653_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket653 : List (List Int) := [w653_0,w653_1,w653_2,w653_3,w653_4,w653_5,w653_6,w653_7,w653_8,w653_9,w653_10,w653_11,w653_12,w653_13]
private theorem cov653 : dfaShardWords suffix653 6 = bucket653 := by decide +kernel
theorem close653 (v : List Int) (hv : v ∈ dfaShardWords suffix653 6) : ClosedSkeleton12 v := by
  rw [cov653] at hv
  simp only [bucket653,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k653_0
  · exact hv.symm ▸ k653_1
  · exact hv.symm ▸ k653_2
  · exact hv.symm ▸ k653_3
  · exact hv.symm ▸ k653_4
  · exact hv.symm ▸ k653_5
  · exact hv.symm ▸ k653_6
  · exact hv.symm ▸ k653_7
  · exact hv.symm ▸ k653_8
  · exact hv.symm ▸ k653_9
  · exact hv.symm ▸ k653_10
  · exact hv.symm ▸ k653_11
  · exact hv.symm ▸ k653_12
  · exact hv.symm ▸ k653_13
#print axioms close653
end AK3.Cost13.Batch
