import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix778 : List Int := [-6,1,-6,-6,-1,6]
private def w778_0 : List Int := [6,-1,-6,-1,-1,-1,-6,1,-6,-6,-1,6]
private theorem k778_0 : ClosedSkeleton12 w778_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_1 : List Int := [6,-1,6,-1,-1,-1,-6,1,-6,-6,-1,6]
private theorem k778_1 : ClosedSkeleton12 w778_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,1,-6,-6,-1,6]
private theorem k778_2 : ClosedSkeleton12 w778_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_3 : List Int := [-6,1,1,1,-6,-1,-6,1,-6,-6,-1,6]
private theorem k778_3 : ClosedSkeleton12 w778_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w778_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_3 28 (by decide +kernel))
private def w778_4 : List Int := [1,1,-6,1,-6,-1,-6,1,-6,-6,-1,6]
private theorem k778_4 : ClosedSkeleton12 w778_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_5 : List Int := [-1,-6,1,6,6,-1,-6,1,-6,-6,-1,6]
private theorem k778_5 : ClosedSkeleton12 w778_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_6 : List Int := [6,-1,-6,1,1,1,-6,1,-6,-6,-1,6]
private theorem k778_6 : ClosedSkeleton12 w778_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_7 : List Int := [6,-1,6,1,1,1,-6,1,-6,-6,-1,6]
private theorem k778_7 : ClosedSkeleton12 w778_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w778_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_7 28 (by decide +kernel))
private def w778_8 : List Int := [-1,-1,-1,6,1,1,-6,1,-6,-6,-1,6]
private theorem k778_8 : ClosedSkeleton12 w778_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_9 : List Int := [1,1,1,6,1,1,-6,1,-6,-6,-1,6]
private theorem k778_9 : ClosedSkeleton12 w778_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_9 28 (by decide +kernel))
private def w778_10 : List Int := [-1,-1,6,1,-6,1,-6,1,-6,-6,-1,6]
private theorem k778_10 : ClosedSkeleton12 w778_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_11 : List Int := [6,1,-6,-6,-6,1,-6,1,-6,-6,-1,6]
private theorem k778_11 : ClosedSkeleton12 w778_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_12 : List Int := [1,6,1,6,6,1,-6,1,-6,-6,-1,6]
private theorem k778_12 : ClosedSkeleton12 w778_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_13 : List Int := [6,1,6,6,6,1,-6,1,-6,-6,-1,6]
private theorem k778_13 : ClosedSkeleton12 w778_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_14 : List Int := [6,6,6,6,-1,-6,-6,1,-6,-6,-1,6]
private theorem k778_14 : ClosedSkeleton12 w778_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,1,-6,-6,-1,6]
private theorem k778_15 : ClosedSkeleton12 w778_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket778 : List (List Int) := [w778_0,w778_1,w778_2,w778_3,w778_4,w778_5,w778_6,w778_7,w778_8,w778_9,w778_10,w778_11,w778_12,w778_13,w778_14,w778_15]
private theorem cov778 : dfaShardWords suffix778 6 = bucket778 := by decide +kernel
theorem close778 (v : List Int) (hv : v ∈ dfaShardWords suffix778 6) : ClosedSkeleton12 v := by
  rw [cov778] at hv
  simp only [bucket778,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k778_0
  · exact hv.symm ▸ k778_1
  · exact hv.symm ▸ k778_2
  · exact hv.symm ▸ k778_3
  · exact hv.symm ▸ k778_4
  · exact hv.symm ▸ k778_5
  · exact hv.symm ▸ k778_6
  · exact hv.symm ▸ k778_7
  · exact hv.symm ▸ k778_8
  · exact hv.symm ▸ k778_9
  · exact hv.symm ▸ k778_10
  · exact hv.symm ▸ k778_11
  · exact hv.symm ▸ k778_12
  · exact hv.symm ▸ k778_13
  · exact hv.symm ▸ k778_14
  · exact hv.symm ▸ k778_15
#print axioms close778
end AK3.Cost13.Batch
