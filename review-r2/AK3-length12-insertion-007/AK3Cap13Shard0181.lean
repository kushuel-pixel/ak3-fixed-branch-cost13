import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix181 : List Int := [-6,-1,6,-1,6,-1]
private def w181_0 : List Int := [-1,-1,-1,6,-1,-1,-6,-1,6,-1,6,-1]
private theorem k181_0 : ClosedSkeleton12 w181_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_1 : List Int := [1,1,1,6,-1,-1,-6,-1,6,-1,6,-1]
private theorem k181_1 : ClosedSkeleton12 w181_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_2 : List Int := [6,-1,-6,-6,-6,-1,-6,-1,6,-1,6,-1]
private theorem k181_2 : ClosedSkeleton12 w181_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w181_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 28 (by decide +kernel))
private def w181_3 : List Int := [6,-1,6,6,6,-1,-6,-1,6,-1,6,-1]
private theorem k181_3 : ClosedSkeleton12 w181_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w181_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_3 28 (by decide +kernel))
private def w181_4 : List Int := [-6,-6,-1,-6,1,1,-6,-1,6,-1,6,-1]
private theorem k181_4 : ClosedSkeleton12 w181_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w181_4 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_4 28 (by decide +kernel))
private def w181_5 : List Int := [-6,-6,-1,6,1,1,-6,-1,6,-1,6,-1]
private theorem k181_5 : ClosedSkeleton12 w181_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_5 28 (by decide +kernel))
private def w181_6 : List Int := [-6,-1,-1,-1,-6,1,-6,-1,6,-1,6,-1]
private theorem k181_6 : ClosedSkeleton12 w181_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_7 : List Int := [-6,1,1,1,-6,1,-6,-1,6,-1,6,-1]
private theorem k181_7 : ClosedSkeleton12 w181_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_7 28 (by decide +kernel))
private def w181_8 : List Int := [1,1,-6,1,-6,1,-6,-1,6,-1,6,-1]
private theorem k181_8 : ClosedSkeleton12 w181_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_9 : List Int := [-1,-6,1,6,6,1,-6,-1,6,-1,6,-1]
private theorem k181_9 : ClosedSkeleton12 w181_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_10 : List Int := [1,-6,-6,-1,-1,-6,-6,-1,6,-1,6,-1]
private theorem k181_10 : ClosedSkeleton12 w181_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_11 : List Int := [-1,-1,-6,-6,1,-6,-6,-1,6,-1,6,-1]
private theorem k181_11 : ClosedSkeleton12 w181_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_12 : List Int := [-6,1,-6,1,-6,-6,-6,-1,6,-1,6,-1]
private theorem k181_12 : ClosedSkeleton12 w181_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_13 : List Int := [-6,-6,1,-6,-6,-6,-6,-1,6,-1,6,-1]
private theorem k181_13 : ClosedSkeleton12 w181_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket181 : List (List Int) := [w181_0,w181_1,w181_2,w181_3,w181_4,w181_5,w181_6,w181_7,w181_8,w181_9,w181_10,w181_11,w181_12,w181_13]
private theorem cov181 : dfaShardWords suffix181 6 = bucket181 := by decide +kernel
theorem close181 (v : List Int) (hv : v ∈ dfaShardWords suffix181 6) : ClosedSkeleton12 v := by
  rw [cov181] at hv
  simp only [bucket181,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k181_0
  · exact hv.symm ▸ k181_1
  · exact hv.symm ▸ k181_2
  · exact hv.symm ▸ k181_3
  · exact hv.symm ▸ k181_4
  · exact hv.symm ▸ k181_5
  · exact hv.symm ▸ k181_6
  · exact hv.symm ▸ k181_7
  · exact hv.symm ▸ k181_8
  · exact hv.symm ▸ k181_9
  · exact hv.symm ▸ k181_10
  · exact hv.symm ▸ k181_11
  · exact hv.symm ▸ k181_12
  · exact hv.symm ▸ k181_13
#print axioms close181
end AK3.Cost13.Batch
