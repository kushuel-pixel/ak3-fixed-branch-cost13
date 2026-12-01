import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix747 : List Int := [-1,-1,6,-1,-1,6]
private def w747_0 : List Int := [-6,-6,1,-6,-1,-1,-1,-1,6,-1,-1,6]
private theorem k747_0 : ClosedSkeleton12 w747_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_0 28 (by decide +kernel))
private def w747_1 : List Int := [1,1,-6,-1,-6,-1,-1,-1,6,-1,-1,6]
private theorem k747_1 : ClosedSkeleton12 w747_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_2 : List Int := [-1,-6,-1,6,6,-1,-1,-1,6,-1,-1,6]
private theorem k747_2 : ClosedSkeleton12 w747_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_2 28 (by decide +kernel))
private def w747_3 : List Int := [-6,1,1,-6,-1,-6,-1,-1,6,-1,-1,6]
private theorem k747_3 : ClosedSkeleton12 w747_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_4 : List Int := [1,1,-6,-6,-1,-6,-1,-1,6,-1,-1,6]
private theorem k747_4 : ClosedSkeleton12 w747_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_5 : List Int := [-1,-6,-6,1,1,-6,-1,-1,6,-1,-1,6]
private theorem k747_5 : ClosedSkeleton12 w747_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_5 28 (by decide +kernel))
private def w747_6 : List Int := [1,6,1,1,-6,-6,-1,-1,6,-1,-1,6]
private theorem k747_6 : ClosedSkeleton12 w747_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w747_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w747_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_6 28 (by decide +kernel))
private def w747_7 : List Int := [6,1,6,1,-6,-6,-1,-1,6,-1,-1,6]
private theorem k747_7 : ClosedSkeleton12 w747_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_8 : List Int := [-1,-1,-6,-6,-1,6,-1,-1,6,-1,-1,6]
private theorem k747_8 : ClosedSkeleton12 w747_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_8 28 (by decide +kernel))
private def w747_9 : List Int := [1,-6,-6,1,1,6,-1,-1,6,-1,-1,6]
private theorem k747_9 : ClosedSkeleton12 w747_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_10 : List Int := [6,-1,-1,6,1,6,-1,-1,6,-1,-1,6]
private theorem k747_10 : ClosedSkeleton12 w747_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_11 : List Int := [-6,-1,-6,-1,6,6,-1,-1,6,-1,-1,6]
private theorem k747_11 : ClosedSkeleton12 w747_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_12 : List Int := [-1,6,1,1,6,6,-1,-1,6,-1,-1,6]
private theorem k747_12 : ClosedSkeleton12 w747_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket747 : List (List Int) := [w747_0,w747_1,w747_2,w747_3,w747_4,w747_5,w747_6,w747_7,w747_8,w747_9,w747_10,w747_11,w747_12]
private theorem cov747 : dfaShardWords suffix747 6 = bucket747 := by decide +kernel
theorem close747 (v : List Int) (hv : v ∈ dfaShardWords suffix747 6) : ClosedSkeleton12 v := by
  rw [cov747] at hv
  simp only [bucket747,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k747_0
  · exact hv.symm ▸ k747_1
  · exact hv.symm ▸ k747_2
  · exact hv.symm ▸ k747_3
  · exact hv.symm ▸ k747_4
  · exact hv.symm ▸ k747_5
  · exact hv.symm ▸ k747_6
  · exact hv.symm ▸ k747_7
  · exact hv.symm ▸ k747_8
  · exact hv.symm ▸ k747_9
  · exact hv.symm ▸ k747_10
  · exact hv.symm ▸ k747_11
  · exact hv.symm ▸ k747_12
#print axioms close747
end AK3.Cost13.Batch
