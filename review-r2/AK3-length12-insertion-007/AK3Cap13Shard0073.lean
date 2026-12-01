import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix73 : List Int := [-6,-1,6,6,-1,-1]
private def w73_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,-1,6,6,-1,-1]
private theorem k73_0 : ClosedSkeleton12 w73_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_1 : List Int := [-6,1,6,6,-1,-1,-6,-1,6,6,-1,-1]
private theorem k73_1 : ClosedSkeleton12 w73_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,-1,6,6,-1,-1]
private theorem k73_2 : ClosedSkeleton12 w73_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_3 : List Int := [1,-6,-6,-1,6,-1,-6,-1,6,6,-1,-1]
private theorem k73_3 : ClosedSkeleton12 w73_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_4 : List Int := [-1,6,-1,-6,1,1,-6,-1,6,6,-1,-1]
private theorem k73_4 : ClosedSkeleton12 w73_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w73_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w73_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w73_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_4 28 (by decide +kernel))
private def w73_5 : List Int := [1,6,-1,6,1,1,-6,-1,6,6,-1,-1]
private theorem k73_5 : ClosedSkeleton12 w73_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_6 : List Int := [6,6,-1,-1,-6,1,-6,-1,6,6,-1,-1]
private theorem k73_6 : ClosedSkeleton12 w73_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_7 : List Int := [-1,6,6,-1,-6,1,-6,-1,6,6,-1,-1]
private theorem k73_7 : ClosedSkeleton12 w73_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_8 : List Int := [-6,-1,-1,6,6,1,-6,-1,6,6,-1,-1]
private theorem k73_8 : ClosedSkeleton12 w73_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,-1,6,6,-1,-1]
private theorem k73_9 : ClosedSkeleton12 w73_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w73_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w73_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w73_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_9 28 (by decide +kernel))
private def w73_10 : List Int := [-6,-6,-1,6,-1,-6,-6,-1,6,6,-1,-1]
private theorem k73_10 : ClosedSkeleton12 w73_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_11 : List Int := [6,-1,-6,1,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_11 : ClosedSkeleton12 w73_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_12 : List Int := [6,-1,6,1,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_12 : ClosedSkeleton12 w73_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_13 : List Int := [-1,-1,-1,6,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_13 : ClosedSkeleton12 w73_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_14 : List Int := [1,1,1,6,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_14 : ClosedSkeleton12 w73_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_15 : List Int := [-1,-1,6,1,-6,-6,-6,-1,6,6,-1,-1]
private theorem k73_15 : ClosedSkeleton12 w73_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_16 : List Int := [6,1,-6,-6,-6,-6,-6,-1,6,6,-1,-1]
private theorem k73_16 : ClosedSkeleton12 w73_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket73 : List (List Int) := [w73_0,w73_1,w73_2,w73_3,w73_4,w73_5,w73_6,w73_7,w73_8,w73_9,w73_10,w73_11,w73_12,w73_13,w73_14,w73_15,w73_16]
private theorem cov73 : dfaShardWords suffix73 6 = bucket73 := by decide +kernel
theorem close73 (v : List Int) (hv : v ∈ dfaShardWords suffix73 6) : ClosedSkeleton12 v := by
  rw [cov73] at hv
  simp only [bucket73,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k73_0
  · exact hv.symm ▸ k73_1
  · exact hv.symm ▸ k73_2
  · exact hv.symm ▸ k73_3
  · exact hv.symm ▸ k73_4
  · exact hv.symm ▸ k73_5
  · exact hv.symm ▸ k73_6
  · exact hv.symm ▸ k73_7
  · exact hv.symm ▸ k73_8
  · exact hv.symm ▸ k73_9
  · exact hv.symm ▸ k73_10
  · exact hv.symm ▸ k73_11
  · exact hv.symm ▸ k73_12
  · exact hv.symm ▸ k73_13
  · exact hv.symm ▸ k73_14
  · exact hv.symm ▸ k73_15
  · exact hv.symm ▸ k73_16
#print axioms close73
end AK3.Cost13.Batch
