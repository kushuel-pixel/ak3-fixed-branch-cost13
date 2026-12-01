import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix464 : List Int := [-6,-6,-1,6,6,1]
private def w464_0 : List Int := [-1,-1,-1,6,-1,-1,-6,-6,-1,6,6,1]
private theorem k464_0 : ClosedSkeleton12 w464_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w464_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_0 28 (by decide +kernel))
private def w464_1 : List Int := [1,1,1,6,-1,-1,-6,-6,-1,6,6,1]
private theorem k464_1 : ClosedSkeleton12 w464_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_2 : List Int := [6,-1,-6,-6,-6,-1,-6,-6,-1,6,6,1]
private theorem k464_2 : ClosedSkeleton12 w464_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w464_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_2 28 (by decide +kernel))
private def w464_3 : List Int := [6,-1,6,6,6,-1,-6,-6,-1,6,6,1]
private theorem k464_3 : ClosedSkeleton12 w464_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_4 : List Int := [-6,-6,-1,-6,1,1,-6,-6,-1,6,6,1]
private theorem k464_4 : ClosedSkeleton12 w464_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w464_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w464_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_4 28 (by decide +kernel))
private def w464_5 : List Int := [-6,-6,-1,6,1,1,-6,-6,-1,6,6,1]
private theorem k464_5 : ClosedSkeleton12 w464_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_6 : List Int := [-6,-1,-1,-1,-6,1,-6,-6,-1,6,6,1]
private theorem k464_6 : ClosedSkeleton12 w464_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_7 : List Int := [-6,1,1,1,-6,1,-6,-6,-1,6,6,1]
private theorem k464_7 : ClosedSkeleton12 w464_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_8 : List Int := [1,1,-6,1,-6,1,-6,-6,-1,6,6,1]
private theorem k464_8 : ClosedSkeleton12 w464_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_9 : List Int := [-1,-6,1,6,6,1,-6,-6,-1,6,6,1]
private theorem k464_9 : ClosedSkeleton12 w464_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w464_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_9 28 (by decide +kernel))
private def w464_10 : List Int := [1,-6,-6,-1,-1,-6,-6,-6,-1,6,6,1]
private theorem k464_10 : ClosedSkeleton12 w464_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_11 : List Int := [-1,-1,-6,-6,1,-6,-6,-6,-1,6,6,1]
private theorem k464_11 : ClosedSkeleton12 w464_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_12 : List Int := [-6,1,-6,1,-6,-6,-6,-6,-1,6,6,1]
private theorem k464_12 : ClosedSkeleton12 w464_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_13 : List Int := [-6,-6,1,-6,-6,-6,-6,-6,-1,6,6,1]
private theorem k464_13 : ClosedSkeleton12 w464_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket464 : List (List Int) := [w464_0,w464_1,w464_2,w464_3,w464_4,w464_5,w464_6,w464_7,w464_8,w464_9,w464_10,w464_11,w464_12,w464_13]
private theorem cov464 : dfaShardWords suffix464 6 = bucket464 := by decide +kernel
theorem close464 (v : List Int) (hv : v ∈ dfaShardWords suffix464 6) : ClosedSkeleton12 v := by
  rw [cov464] at hv
  simp only [bucket464,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k464_0
  · exact hv.symm ▸ k464_1
  · exact hv.symm ▸ k464_2
  · exact hv.symm ▸ k464_3
  · exact hv.symm ▸ k464_4
  · exact hv.symm ▸ k464_5
  · exact hv.symm ▸ k464_6
  · exact hv.symm ▸ k464_7
  · exact hv.symm ▸ k464_8
  · exact hv.symm ▸ k464_9
  · exact hv.symm ▸ k464_10
  · exact hv.symm ▸ k464_11
  · exact hv.symm ▸ k464_12
  · exact hv.symm ▸ k464_13
#print axioms close464
end AK3.Cost13.Batch
