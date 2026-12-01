import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix948 : List Int := [-1,-6,-1,6,6,6]
private def w948_0 : List Int := [6,-1,-1,-1,-1,-1,-1,-6,-1,6,6,6]
private theorem k948_0 : ClosedSkeleton12 w948_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w948_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w948_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w948_1 : List Int := [-1,-6,1,-6,-1,-1,-1,-6,-1,6,6,6]
private theorem k948_1 : ClosedSkeleton12 w948_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_2 : List Int := [-6,-6,1,1,-6,-1,-1,-6,-1,6,6,6]
private theorem k948_2 : ClosedSkeleton12 w948_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_3 : List Int := [6,1,1,-6,-6,-1,-1,-6,-1,6,6,6]
private theorem k948_3 : ClosedSkeleton12 w948_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w948_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_3 28 (by decide +kernel))
private def w948_4 : List Int := [-6,-6,1,1,6,-1,-1,-6,-1,6,6,6]
private theorem k948_4 : ClosedSkeleton12 w948_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w948_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_4 28 (by decide +kernel))
private def w948_5 : List Int := [6,1,1,6,6,-1,-1,-6,-1,6,6,6]
private theorem k948_5 : ClosedSkeleton12 w948_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w948_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 28 (by decide +kernel))
private def w948_6 : List Int := [-6,1,-6,-1,-1,6,-1,-6,-1,6,6,6]
private theorem k948_6 : ClosedSkeleton12 w948_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_7 : List Int := [6,6,1,-6,1,6,-1,-6,-1,6,6,6]
private theorem k948_7 : ClosedSkeleton12 w948_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_8 : List Int := [-1,-1,6,1,6,6,-1,-6,-1,6,6,6]
private theorem k948_8 : ClosedSkeleton12 w948_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket948 : List (List Int) := [w948_0,w948_1,w948_2,w948_3,w948_4,w948_5,w948_6,w948_7,w948_8]
private theorem cov948 : dfaShardWords suffix948 6 = bucket948 := by decide +kernel
theorem close948 (v : List Int) (hv : v ∈ dfaShardWords suffix948 6) : ClosedSkeleton12 v := by
  rw [cov948] at hv
  simp only [bucket948,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k948_0
  · exact hv.symm ▸ k948_1
  · exact hv.symm ▸ k948_2
  · exact hv.symm ▸ k948_3
  · exact hv.symm ▸ k948_4
  · exact hv.symm ▸ k948_5
  · exact hv.symm ▸ k948_6
  · exact hv.symm ▸ k948_7
  · exact hv.symm ▸ k948_8
#print axioms close948
end AK3.Cost13.Batch
