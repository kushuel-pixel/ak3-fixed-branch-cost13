import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix956 : List Int := [6,1,1,6,6,6]
private def w956_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,1,6,6,6]
private theorem k956_0 : ClosedSkeleton12 w956_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_1 : List Int := [-6,1,6,6,6,-1,6,1,1,6,6,6]
private theorem k956_1 : ClosedSkeleton12 w956_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w956_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_1 28 (by decide +kernel))
private def w956_2 : List Int := [-1,-6,1,1,1,1,6,1,1,6,6,6]
private theorem k956_2 : ClosedSkeleton12 w956_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w956_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_2 28 (by decide +kernel))
private def w956_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,1,6,6,6]
private theorem k956_3 : ClosedSkeleton12 w956_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_4 : List Int := [6,6,6,-1,-6,1,6,1,1,6,6,6]
private theorem k956_4 : ClosedSkeleton12 w956_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 28 (by decide +kernel))
private def w956_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,1,6,6,6]
private theorem k956_5 : ClosedSkeleton12 w956_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w956_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w956_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_5 28 (by decide +kernel))
private def w956_6 : List Int := [-6,-1,6,6,6,1,6,1,1,6,6,6]
private theorem k956_6 : ClosedSkeleton12 w956_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,1,6,6,6]
private theorem k956_7 : ClosedSkeleton12 w956_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_8 : List Int := [-6,-6,1,1,1,6,6,1,1,6,6,6]
private theorem k956_8 : ClosedSkeleton12 w956_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_9 : List Int := [6,1,1,-6,1,6,6,1,1,6,6,6]
private theorem k956_9 : ClosedSkeleton12 w956_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_10 : List Int := [6,1,1,6,1,6,6,1,1,6,6,6]
private theorem k956_10 : ClosedSkeleton12 w956_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_11 : List Int := [-6,-1,6,1,6,6,6,1,1,6,6,6]
private theorem k956_11 : ClosedSkeleton12 w956_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_11 28 (by decide +kernel))
def bucket956 : List (List Int) := [w956_0,w956_1,w956_2,w956_3,w956_4,w956_5,w956_6,w956_7,w956_8,w956_9,w956_10,w956_11]
private theorem cov956 : dfaShardWords suffix956 6 = bucket956 := by decide +kernel
theorem close956 (v : List Int) (hv : v ∈ dfaShardWords suffix956 6) : ClosedSkeleton12 v := by
  rw [cov956] at hv
  simp only [bucket956,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k956_0
  · exact hv.symm ▸ k956_1
  · exact hv.symm ▸ k956_2
  · exact hv.symm ▸ k956_3
  · exact hv.symm ▸ k956_4
  · exact hv.symm ▸ k956_5
  · exact hv.symm ▸ k956_6
  · exact hv.symm ▸ k956_7
  · exact hv.symm ▸ k956_8
  · exact hv.symm ▸ k956_9
  · exact hv.symm ▸ k956_10
  · exact hv.symm ▸ k956_11
#print axioms close956
end AK3.Cost13.Batch
