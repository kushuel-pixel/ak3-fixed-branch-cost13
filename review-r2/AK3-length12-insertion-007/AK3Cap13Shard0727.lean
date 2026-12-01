import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix727 : List Int := [1,-6,-6,-6,-6,-6]
private def w727_0 : List Int := [6,6,1,1,1,1,1,-6,-6,-6,-6,-6]
private theorem k727_0 : ClosedSkeleton12 w727_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w727_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w727_1 : List Int := [1,1,6,6,1,1,1,-6,-6,-6,-6,-6]
private theorem k727_1 : ClosedSkeleton12 w727_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_2 : List Int := [-6,-1,6,1,-6,1,1,-6,-6,-6,-6,-6]
private theorem k727_2 : ClosedSkeleton12 w727_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_3 : List Int := [6,-1,-6,1,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_3 : ClosedSkeleton12 w727_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_4 : List Int := [6,-1,6,1,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_4 : ClosedSkeleton12 w727_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_5 : List Int := [-1,-1,-1,6,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_5 : ClosedSkeleton12 w727_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_6 : List Int := [1,1,1,6,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_6 : ClosedSkeleton12 w727_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 28 (by decide +kernel))
private def w727_7 : List Int := [-6,1,-6,-6,-1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_7 : ClosedSkeleton12 w727_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_8 : List Int := [-1,-6,-1,6,-1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_8 : ClosedSkeleton12 w727_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_9 : List Int := [-6,1,-6,-6,1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_9 : ClosedSkeleton12 w727_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 28 (by decide +kernel))
private def w727_10 : List Int := [-1,-6,-1,6,1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_10 : ClosedSkeleton12 w727_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_11 : List Int := [-6,-1,-1,-6,-6,-6,1,-6,-6,-6,-6,-6]
private theorem k727_11 : ClosedSkeleton12 w727_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_12 : List Int := [1,6,1,6,-1,6,1,-6,-6,-6,-6,-6]
private theorem k727_12 : ClosedSkeleton12 w727_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_13 : List Int := [6,1,6,6,-1,6,1,-6,-6,-6,-6,-6]
private theorem k727_13 : ClosedSkeleton12 w727_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 28 (by decide +kernel))
private def w727_14 : List Int := [-1,6,-1,-6,1,6,1,-6,-6,-6,-6,-6]
private theorem k727_14 : ClosedSkeleton12 w727_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 28 (by decide +kernel))
private def w727_15 : List Int := [1,6,-1,6,1,6,1,-6,-6,-6,-6,-6]
private theorem k727_15 : ClosedSkeleton12 w727_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_16 : List Int := [-6,-1,-1,6,6,6,1,-6,-6,-6,-6,-6]
private theorem k727_16 : ClosedSkeleton12 w727_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w727_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w727_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w727_16 28 (by decide +kernel))
def bucket727 : List (List Int) := [w727_0,w727_1,w727_2,w727_3,w727_4,w727_5,w727_6,w727_7,w727_8,w727_9,w727_10,w727_11,w727_12,w727_13,w727_14,w727_15,w727_16]
private theorem cov727 : dfaShardWords suffix727 6 = bucket727 := by decide +kernel
theorem close727 (v : List Int) (hv : v ∈ dfaShardWords suffix727 6) : ClosedSkeleton12 v := by
  rw [cov727] at hv
  simp only [bucket727,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k727_0
  · exact hv.symm ▸ k727_1
  · exact hv.symm ▸ k727_2
  · exact hv.symm ▸ k727_3
  · exact hv.symm ▸ k727_4
  · exact hv.symm ▸ k727_5
  · exact hv.symm ▸ k727_6
  · exact hv.symm ▸ k727_7
  · exact hv.symm ▸ k727_8
  · exact hv.symm ▸ k727_9
  · exact hv.symm ▸ k727_10
  · exact hv.symm ▸ k727_11
  · exact hv.symm ▸ k727_12
  · exact hv.symm ▸ k727_13
  · exact hv.symm ▸ k727_14
  · exact hv.symm ▸ k727_15
  · exact hv.symm ▸ k727_16
#print axioms close727
end AK3.Cost13.Batch
