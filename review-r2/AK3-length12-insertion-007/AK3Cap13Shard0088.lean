import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix88 : List Int := [1,6,-1,-1,-6,-1]
private def w88_0 : List Int := [-6,-6,-1,-6,1,1,1,6,-1,-1,-6,-1]
private theorem k88_0 : ClosedSkeleton12 w88_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_1 : List Int := [-6,-6,-1,6,1,1,1,6,-1,-1,-6,-1]
private theorem k88_1 : ClosedSkeleton12 w88_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w88_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w88_1 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_1 28 (by decide +kernel))
private def w88_2 : List Int := [-6,-1,-1,-1,-6,1,1,6,-1,-1,-6,-1]
private theorem k88_2 : ClosedSkeleton12 w88_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_3 : List Int := [-6,1,1,1,-6,1,1,6,-1,-1,-6,-1]
private theorem k88_3 : ClosedSkeleton12 w88_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_4 : List Int := [1,1,-6,1,-6,1,1,6,-1,-1,-6,-1]
private theorem k88_4 : ClosedSkeleton12 w88_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_4 28 (by decide +kernel))
private def w88_5 : List Int := [-1,-6,1,6,6,1,1,6,-1,-1,-6,-1]
private theorem k88_5 : ClosedSkeleton12 w88_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_6 : List Int := [1,-6,-6,-1,-1,-6,1,6,-1,-1,-6,-1]
private theorem k88_6 : ClosedSkeleton12 w88_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_7 : List Int := [-1,-1,-6,-6,1,-6,1,6,-1,-1,-6,-1]
private theorem k88_7 : ClosedSkeleton12 w88_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_8 : List Int := [-6,1,-6,1,-6,-6,1,6,-1,-1,-6,-1]
private theorem k88_8 : ClosedSkeleton12 w88_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w88_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 28 (by decide +kernel))
private def w88_9 : List Int := [-6,-6,1,-6,-6,-6,1,6,-1,-1,-6,-1]
private theorem k88_9 : ClosedSkeleton12 w88_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w88_9 28 gates3 roots3) links3 (by decide +kernel)))
private def w88_10 : List Int := [-6,-1,-1,-6,1,6,1,6,-1,-1,-6,-1]
private theorem k88_10 : ClosedSkeleton12 w88_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w88_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_10 28 (by decide +kernel))
private def w88_11 : List Int := [1,6,-1,-1,6,6,1,6,-1,-1,-6,-1]
private theorem k88_11 : ClosedSkeleton12 w88_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_12 : List Int := [-6,-6,1,6,6,6,1,6,-1,-1,-6,-1]
private theorem k88_12 : ClosedSkeleton12 w88_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket88 : List (List Int) := [w88_0,w88_1,w88_2,w88_3,w88_4,w88_5,w88_6,w88_7,w88_8,w88_9,w88_10,w88_11,w88_12]
private theorem cov88 : dfaShardWords suffix88 6 = bucket88 := by decide +kernel
theorem close88 (v : List Int) (hv : v ∈ dfaShardWords suffix88 6) : ClosedSkeleton12 v := by
  rw [cov88] at hv
  simp only [bucket88,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k88_0
  · exact hv.symm ▸ k88_1
  · exact hv.symm ▸ k88_2
  · exact hv.symm ▸ k88_3
  · exact hv.symm ▸ k88_4
  · exact hv.symm ▸ k88_5
  · exact hv.symm ▸ k88_6
  · exact hv.symm ▸ k88_7
  · exact hv.symm ▸ k88_8
  · exact hv.symm ▸ k88_9
  · exact hv.symm ▸ k88_10
  · exact hv.symm ▸ k88_11
  · exact hv.symm ▸ k88_12
#print axioms close88
end AK3.Cost13.Batch
