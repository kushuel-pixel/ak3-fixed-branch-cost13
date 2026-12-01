import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix639 : List Int := [-1,-1,6,6,1,-6]
private def w639_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,-1,6,6,1,-6]
private theorem k639_0 : ClosedSkeleton12 w639_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_0 28 (by decide +kernel))
private def w639_1 : List Int := [-6,1,-6,-1,-6,-1,-1,-1,6,6,1,-6]
private theorem k639_1 : ClosedSkeleton12 w639_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_1 28 (by decide +kernel))
private def w639_2 : List Int := [6,1,-6,1,-6,-1,-1,-1,6,6,1,-6]
private theorem k639_2 : ClosedSkeleton12 w639_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_3 : List Int := [-6,-1,-6,-1,6,-1,-1,-1,6,6,1,-6]
private theorem k639_3 : ClosedSkeleton12 w639_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_4 : List Int := [-1,6,1,1,6,-1,-1,-1,6,6,1,-6]
private theorem k639_4 : ClosedSkeleton12 w639_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_5 : List Int := [-1,6,-1,-6,-1,-6,-1,-1,6,6,1,-6]
private theorem k639_5 : ClosedSkeleton12 w639_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_5 28 (by decide +kernel))
private def w639_6 : List Int := [1,6,-1,6,-1,-6,-1,-1,6,6,1,-6]
private theorem k639_6 : ClosedSkeleton12 w639_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w639_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w639_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_6 28 (by decide +kernel))
private def w639_7 : List Int := [-1,-6,-1,-6,1,-6,-1,-1,6,6,1,-6]
private theorem k639_7 : ClosedSkeleton12 w639_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_8 : List Int := [-6,1,6,6,1,-6,-1,-1,6,6,1,-6]
private theorem k639_8 : ClosedSkeleton12 w639_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,-1,6,6,1,-6]
private theorem k639_9 : ClosedSkeleton12 w639_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 28 (by decide +kernel))
private def w639_10 : List Int := [6,-1,-6,-6,-1,6,-1,-1,6,6,1,-6]
private theorem k639_10 : ClosedSkeleton12 w639_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 28 (by decide +kernel))
private def w639_11 : List Int := [6,-1,6,6,-1,6,-1,-1,6,6,1,-6]
private theorem k639_11 : ClosedSkeleton12 w639_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_12 : List Int := [6,1,1,1,1,6,-1,-1,6,6,1,-6]
private theorem k639_12 : ClosedSkeleton12 w639_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_12 28 (by decide +kernel))
private def w639_13 : List Int := [-1,-6,1,-6,1,6,-1,-1,6,6,1,-6]
private theorem k639_13 : ClosedSkeleton12 w639_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_13 28 (by decide +kernel))
def bucket639 : List (List Int) := [w639_0,w639_1,w639_2,w639_3,w639_4,w639_5,w639_6,w639_7,w639_8,w639_9,w639_10,w639_11,w639_12,w639_13]
private theorem cov639 : dfaShardWords suffix639 6 = bucket639 := by decide +kernel
theorem close639 (v : List Int) (hv : v ∈ dfaShardWords suffix639 6) : ClosedSkeleton12 v := by
  rw [cov639] at hv
  simp only [bucket639,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k639_0
  · exact hv.symm ▸ k639_1
  · exact hv.symm ▸ k639_2
  · exact hv.symm ▸ k639_3
  · exact hv.symm ▸ k639_4
  · exact hv.symm ▸ k639_5
  · exact hv.symm ▸ k639_6
  · exact hv.symm ▸ k639_7
  · exact hv.symm ▸ k639_8
  · exact hv.symm ▸ k639_9
  · exact hv.symm ▸ k639_10
  · exact hv.symm ▸ k639_11
  · exact hv.symm ▸ k639_12
  · exact hv.symm ▸ k639_13
#print axioms close639
end AK3.Cost13.Batch
