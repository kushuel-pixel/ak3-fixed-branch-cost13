import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix958 : List Int := [1,-6,1,6,6,6]
private def w958_0 : List Int := [1,-6,-1,-6,1,1,1,-6,1,6,6,6]
private theorem k958_0 : ClosedSkeleton12 w958_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_1 : List Int := [1,-6,1,-6,1,1,1,-6,1,6,6,6]
private theorem k958_1 : ClosedSkeleton12 w958_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,1,6,6,6]
private theorem k958_2 : ClosedSkeleton12 w958_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_2 28 (by decide +kernel))
private def w958_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,1,6,6,6]
private theorem k958_3 : ClosedSkeleton12 w958_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,1,6,6,6]
private theorem k958_4 : ClosedSkeleton12 w958_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_5 : List Int := [6,6,1,-6,-1,-6,1,-6,1,6,6,6]
private theorem k958_5 : ClosedSkeleton12 w958_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_6 : List Int := [-6,1,-6,1,1,-6,1,-6,1,6,6,6]
private theorem k958_6 : ClosedSkeleton12 w958_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,1,6,6,6]
private theorem k958_7 : ClosedSkeleton12 w958_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w958_7 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_7 28 (by decide +kernel))
private def w958_8 : List Int := [1,1,6,-1,-6,-6,1,-6,1,6,6,6]
private theorem k958_8 : ClosedSkeleton12 w958_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w958_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 28 (by decide +kernel))
private def w958_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,1,6,6,6]
private theorem k958_9 : ClosedSkeleton12 w958_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w958_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_9 28 (by decide +kernel))
private def w958_10 : List Int := [6,6,-1,-6,-1,6,1,-6,1,6,6,6]
private theorem k958_10 : ClosedSkeleton12 w958_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w958_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_10 28 (by decide +kernel))
private def w958_11 : List Int := [-6,-1,-6,1,1,6,1,-6,1,6,6,6]
private theorem k958_11 : ClosedSkeleton12 w958_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_12 : List Int := [1,6,-1,6,6,6,1,-6,1,6,6,6]
private theorem k958_12 : ClosedSkeleton12 w958_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket958 : List (List Int) := [w958_0,w958_1,w958_2,w958_3,w958_4,w958_5,w958_6,w958_7,w958_8,w958_9,w958_10,w958_11,w958_12]
private theorem cov958 : dfaShardWords suffix958 6 = bucket958 := by decide +kernel
theorem close958 (v : List Int) (hv : v ∈ dfaShardWords suffix958 6) : ClosedSkeleton12 v := by
  rw [cov958] at hv
  simp only [bucket958,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k958_0
  · exact hv.symm ▸ k958_1
  · exact hv.symm ▸ k958_2
  · exact hv.symm ▸ k958_3
  · exact hv.symm ▸ k958_4
  · exact hv.symm ▸ k958_5
  · exact hv.symm ▸ k958_6
  · exact hv.symm ▸ k958_7
  · exact hv.symm ▸ k958_8
  · exact hv.symm ▸ k958_9
  · exact hv.symm ▸ k958_10
  · exact hv.symm ▸ k958_11
  · exact hv.symm ▸ k958_12
#print axioms close958
end AK3.Cost13.Batch
