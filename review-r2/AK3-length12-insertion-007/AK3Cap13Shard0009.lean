import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix9 : List Int := [-1,-1,-6,-1,-1,-1]
private def w9_0 : List Int := [-1,6,1,-6,-1,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_0 : ClosedSkeleton12 w9_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w9_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_0 28 (by decide +kernel))
private def w9_1 : List Int := [-1,6,1,6,-1,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_1 : ClosedSkeleton12 w9_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_2 : List Int := [6,6,1,1,-6,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_2 : ClosedSkeleton12 w9_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_3 : List Int := [-1,-1,-1,-1,6,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_3 : ClosedSkeleton12 w9_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_4 : List Int := [-6,1,1,6,6,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_4 : ClosedSkeleton12 w9_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_5 : List Int := [6,1,6,-1,-1,-6,-1,-1,-6,-1,-1,-1]
private theorem k9_5 : ClosedSkeleton12 w9_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_6 : List Int := [-6,-6,1,6,1,-6,-1,-1,-6,-1,-1,-1]
private theorem k9_6 : ClosedSkeleton12 w9_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_6 28 (by decide +kernel))
private def w9_7 : List Int := [-1,6,-1,-6,-6,-6,-1,-1,-6,-1,-1,-1]
private theorem k9_7 : ClosedSkeleton12 w9_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w9_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w9_7 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_7 28 (by decide +kernel))
private def w9_8 : List Int := [6,1,-6,-1,-1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_8 : ClosedSkeleton12 w9_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_9 : List Int := [6,6,1,-6,-1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_9 : ClosedSkeleton12 w9_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w9_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_9 28 (by decide +kernel))
private def w9_10 : List Int := [-6,1,-6,1,1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_10 : ClosedSkeleton12 w9_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_11 : List Int := [-6,-6,1,-6,1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_11 : ClosedSkeleton12 w9_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_12 : List Int := [-1,-1,6,-1,6,6,-1,-1,-6,-1,-1,-1]
private theorem k9_12 : ClosedSkeleton12 w9_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_13 : List Int := [-1,6,-1,6,6,6,-1,-1,-6,-1,-1,-1]
private theorem k9_13 : ClosedSkeleton12 w9_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket9 : List (List Int) := [w9_0,w9_1,w9_2,w9_3,w9_4,w9_5,w9_6,w9_7,w9_8,w9_9,w9_10,w9_11,w9_12,w9_13]
private theorem cov9 : dfaShardWords suffix9 6 = bucket9 := by decide +kernel
theorem close9 (v : List Int) (hv : v ∈ dfaShardWords suffix9 6) : ClosedSkeleton12 v := by
  rw [cov9] at hv
  simp only [bucket9,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k9_0
  · exact hv.symm ▸ k9_1
  · exact hv.symm ▸ k9_2
  · exact hv.symm ▸ k9_3
  · exact hv.symm ▸ k9_4
  · exact hv.symm ▸ k9_5
  · exact hv.symm ▸ k9_6
  · exact hv.symm ▸ k9_7
  · exact hv.symm ▸ k9_8
  · exact hv.symm ▸ k9_9
  · exact hv.symm ▸ k9_10
  · exact hv.symm ▸ k9_11
  · exact hv.symm ▸ k9_12
  · exact hv.symm ▸ k9_13
#print axioms close9
end AK3.Cost13.Batch
