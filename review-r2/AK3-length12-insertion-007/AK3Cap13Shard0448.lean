import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix448 : List Int := [1,-6,-6,1,6,1]
private def w448_0 : List Int := [1,-6,-1,-6,1,1,1,-6,-6,1,6,1]
private theorem k448_0 : ClosedSkeleton12 w448_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_1 : List Int := [1,-6,1,-6,1,1,1,-6,-6,1,6,1]
private theorem k448_1 : ClosedSkeleton12 w448_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w448_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_1 28 (by decide +kernel))
private def w448_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,-6,1,6,1]
private theorem k448_2 : ClosedSkeleton12 w448_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w448_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w448_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w448_2 28 (by decide +kernel))
private def w448_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,-6,1,6,1]
private theorem k448_3 : ClosedSkeleton12 w448_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,-6,1,6,1]
private theorem k448_4 : ClosedSkeleton12 w448_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_5 : List Int := [6,6,1,-6,-1,-6,1,-6,-6,1,6,1]
private theorem k448_5 : ClosedSkeleton12 w448_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w448_5,4) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w448_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w448_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_5 28 (by decide +kernel))
private def w448_6 : List Int := [-6,1,-6,1,1,-6,1,-6,-6,1,6,1]
private theorem k448_6 : ClosedSkeleton12 w448_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,-6,1,6,1]
private theorem k448_7 : ClosedSkeleton12 w448_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_7 28 (by decide +kernel))
private def w448_8 : List Int := [1,1,6,-1,-6,-6,1,-6,-6,1,6,1]
private theorem k448_8 : ClosedSkeleton12 w448_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,-6,1,6,1]
private theorem k448_9 : ClosedSkeleton12 w448_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_9 28 (by decide +kernel))
private def w448_10 : List Int := [6,6,-1,-6,-1,6,1,-6,-6,1,6,1]
private theorem k448_10 : ClosedSkeleton12 w448_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_11 : List Int := [-6,-1,-6,1,1,6,1,-6,-6,1,6,1]
private theorem k448_11 : ClosedSkeleton12 w448_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w448_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 28 (by decide +kernel))
private def w448_12 : List Int := [1,6,-1,6,6,6,1,-6,-6,1,6,1]
private theorem k448_12 : ClosedSkeleton12 w448_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket448 : List (List Int) := [w448_0,w448_1,w448_2,w448_3,w448_4,w448_5,w448_6,w448_7,w448_8,w448_9,w448_10,w448_11,w448_12]
private theorem cov448 : dfaShardWords suffix448 6 = bucket448 := by decide +kernel
theorem close448 (v : List Int) (hv : v ∈ dfaShardWords suffix448 6) : ClosedSkeleton12 v := by
  rw [cov448] at hv
  simp only [bucket448,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k448_0
  · exact hv.symm ▸ k448_1
  · exact hv.symm ▸ k448_2
  · exact hv.symm ▸ k448_3
  · exact hv.symm ▸ k448_4
  · exact hv.symm ▸ k448_5
  · exact hv.symm ▸ k448_6
  · exact hv.symm ▸ k448_7
  · exact hv.symm ▸ k448_8
  · exact hv.symm ▸ k448_9
  · exact hv.symm ▸ k448_10
  · exact hv.symm ▸ k448_11
  · exact hv.symm ▸ k448_12
#print axioms close448
end AK3.Cost13.Batch
