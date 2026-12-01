import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix26 : List Int := [6,6,6,-1,-1,-1]
private def w26_0 : List Int := [1,-6,-1,6,-1,-1,6,6,6,-1,-1,-1]
private theorem k26_0 : ClosedSkeleton12 w26_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_1 : List Int := [1,-6,1,6,-1,-1,6,6,6,-1,-1,-1]
private theorem k26_1 : ClosedSkeleton12 w26_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_2 : List Int := [-1,6,6,1,6,-1,6,6,6,-1,-1,-1]
private theorem k26_2 : ClosedSkeleton12 w26_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w26_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w26_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w26_2 28 (by decide +kernel))
private def w26_3 : List Int := [-1,-6,1,6,1,1,6,6,6,-1,-1,-1]
private theorem k26_3 : ClosedSkeleton12 w26_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_4 : List Int := [-1,-1,-6,-6,-6,1,6,6,6,-1,-1,-1]
private theorem k26_4 : ClosedSkeleton12 w26_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_5 : List Int := [1,6,6,-1,6,1,6,6,6,-1,-1,-1]
private theorem k26_5 : ClosedSkeleton12 w26_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 28 (by decide +kernel))
private def w26_6 : List Int := [1,6,6,1,6,1,6,6,6,-1,-1,-1]
private theorem k26_6 : ClosedSkeleton12 w26_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_7 : List Int := [-1,-1,6,6,6,1,6,6,6,-1,-1,-1]
private theorem k26_7 : ClosedSkeleton12 w26_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w26_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_7 28 (by decide +kernel))
private def w26_8 : List Int := [-1,-6,-1,-1,-1,6,6,6,6,-1,-1,-1]
private theorem k26_8 : ClosedSkeleton12 w26_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_9 : List Int := [-1,-1,-1,-6,-1,6,6,6,6,-1,-1,-1]
private theorem k26_9 : ClosedSkeleton12 w26_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_10 : List Int := [1,1,1,-6,-1,6,6,6,6,-1,-1,-1]
private theorem k26_10 : ClosedSkeleton12 w26_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_11 : List Int := [-1,-6,1,1,1,6,6,6,6,-1,-1,-1]
private theorem k26_11 : ClosedSkeleton12 w26_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_12 : List Int := [-6,-1,6,6,6,6,6,6,6,-1,-1,-1]
private theorem k26_12 : ClosedSkeleton12 w26_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket26 : List (List Int) := [w26_0,w26_1,w26_2,w26_3,w26_4,w26_5,w26_6,w26_7,w26_8,w26_9,w26_10,w26_11,w26_12]
private theorem cov26 : dfaShardWords suffix26 6 = bucket26 := by decide +kernel
theorem close26 (v : List Int) (hv : v ∈ dfaShardWords suffix26 6) : ClosedSkeleton12 v := by
  rw [cov26] at hv
  simp only [bucket26,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k26_0
  · exact hv.symm ▸ k26_1
  · exact hv.symm ▸ k26_2
  · exact hv.symm ▸ k26_3
  · exact hv.symm ▸ k26_4
  · exact hv.symm ▸ k26_5
  · exact hv.symm ▸ k26_6
  · exact hv.symm ▸ k26_7
  · exact hv.symm ▸ k26_8
  · exact hv.symm ▸ k26_9
  · exact hv.symm ▸ k26_10
  · exact hv.symm ▸ k26_11
  · exact hv.symm ▸ k26_12
#print axioms close26
end AK3.Cost13.Batch
