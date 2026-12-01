import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix488 : List Int := [6,-1,-1,-1,-1,-6]
private def w488_0 : List Int := [6,6,-1,-6,-1,-1,6,-1,-1,-1,-1,-6]
private theorem k488_0 : ClosedSkeleton12 w488_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 28 (by decide +kernel))
private def w488_1 : List Int := [-1,-1,6,-1,-6,-1,6,-1,-1,-1,-1,-6]
private theorem k488_1 : ClosedSkeleton12 w488_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_2 : List Int := [1,6,-1,6,6,-1,6,-1,-1,-1,-1,-6]
private theorem k488_2 : ClosedSkeleton12 w488_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_3 : List Int := [-1,6,1,1,1,1,6,-1,-1,-1,-1,-6]
private theorem k488_3 : ClosedSkeleton12 w488_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_4 : List Int := [-6,-6,-6,-1,6,1,6,-1,-1,-1,-1,-6]
private theorem k488_4 : ClosedSkeleton12 w488_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_5 : List Int := [6,6,6,-1,6,1,6,-1,-1,-1,-1,-6]
private theorem k488_5 : ClosedSkeleton12 w488_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 28 (by decide +kernel))
private def w488_6 : List Int := [-1,-6,-6,-1,-1,6,6,-1,-1,-1,-1,-6]
private theorem k488_6 : ClosedSkeleton12 w488_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w488_6 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w488_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w488_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_6 28 (by decide +kernel))
private def w488_7 : List Int := [-6,1,1,-6,1,6,6,-1,-1,-1,-1,-6]
private theorem k488_7 : ClosedSkeleton12 w488_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_8 : List Int := [1,1,-6,-6,1,6,6,-1,-1,-1,-1,-6]
private theorem k488_8 : ClosedSkeleton12 w488_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_9 : List Int := [-1,6,-1,-1,6,6,6,-1,-1,-1,-1,-6]
private theorem k488_9 : ClosedSkeleton12 w488_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_10 : List Int := [-6,-1,-6,1,6,6,6,-1,-1,-1,-1,-6]
private theorem k488_10 : ClosedSkeleton12 w488_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket488 : List (List Int) := [w488_0,w488_1,w488_2,w488_3,w488_4,w488_5,w488_6,w488_7,w488_8,w488_9,w488_10]
private theorem cov488 : dfaShardWords suffix488 6 = bucket488 := by decide +kernel
theorem close488 (v : List Int) (hv : v ∈ dfaShardWords suffix488 6) : ClosedSkeleton12 v := by
  rw [cov488] at hv
  simp only [bucket488,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k488_0
  · exact hv.symm ▸ k488_1
  · exact hv.symm ▸ k488_2
  · exact hv.symm ▸ k488_3
  · exact hv.symm ▸ k488_4
  · exact hv.symm ▸ k488_5
  · exact hv.symm ▸ k488_6
  · exact hv.symm ▸ k488_7
  · exact hv.symm ▸ k488_8
  · exact hv.symm ▸ k488_9
  · exact hv.symm ▸ k488_10
#print axioms close488
end AK3.Cost13.Batch
