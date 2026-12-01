import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix758 : List Int := [6,-1,-1,-6,-1,6]
private def w758_0 : List Int := [6,6,-1,-1,-1,-1,6,-1,-1,-6,-1,6]
private theorem k758_0 : ClosedSkeleton12 w758_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_1 : List Int := [-1,6,6,-1,-1,-1,6,-1,-1,-6,-1,6]
private theorem k758_1 : ClosedSkeleton12 w758_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_2 : List Int := [-6,-1,6,1,-6,-1,6,-1,-1,-6,-1,6]
private theorem k758_2 : ClosedSkeleton12 w758_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_3 : List Int := [6,-1,-6,1,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_3 : ClosedSkeleton12 w758_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_4 : List Int := [6,-1,6,1,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_4 : ClosedSkeleton12 w758_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_5 : List Int := [-1,-1,-1,6,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_5 : ClosedSkeleton12 w758_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w758_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_5 28 (by decide +kernel))
private def w758_6 : List Int := [1,1,1,6,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_6 : ClosedSkeleton12 w758_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_7 : List Int := [-1,6,6,1,1,1,6,-1,-1,-6,-1,6]
private theorem k758_7 : ClosedSkeleton12 w758_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_8 : List Int := [-6,-6,-6,-6,1,1,6,-1,-1,-6,-1,6]
private theorem k758_8 : ClosedSkeleton12 w758_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w758_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_8 28 (by decide +kernel))
private def w758_9 : List Int := [-6,1,6,-1,-6,1,6,-1,-1,-6,-1,6]
private theorem k758_9 : ClosedSkeleton12 w758_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_10 : List Int := [-6,1,6,1,-6,1,6,-1,-1,-6,-1,6]
private theorem k758_10 : ClosedSkeleton12 w758_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w758_10 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_10 28 (by decide +kernel))
private def w758_11 : List Int := [6,1,-6,-1,6,1,6,-1,-1,-6,-1,6]
private theorem k758_11 : ClosedSkeleton12 w758_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_11 28 (by decide +kernel))
private def w758_12 : List Int := [-1,6,1,-6,-1,6,6,-1,-1,-6,-1,6]
private theorem k758_12 : ClosedSkeleton12 w758_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_13 : List Int := [-1,6,1,6,-1,6,6,-1,-1,-6,-1,6]
private theorem k758_13 : ClosedSkeleton12 w758_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w758_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_13 28 (by decide +kernel))
private def w758_14 : List Int := [1,6,-1,-6,1,6,6,-1,-1,-6,-1,6]
private theorem k758_14 : ClosedSkeleton12 w758_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_15 : List Int := [-1,-1,-1,-1,6,6,6,-1,-1,-6,-1,6]
private theorem k758_15 : ClosedSkeleton12 w758_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_16 : List Int := [-6,1,1,6,6,6,6,-1,-1,-6,-1,6]
private theorem k758_16 : ClosedSkeleton12 w758_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket758 : List (List Int) := [w758_0,w758_1,w758_2,w758_3,w758_4,w758_5,w758_6,w758_7,w758_8,w758_9,w758_10,w758_11,w758_12,w758_13,w758_14,w758_15,w758_16]
private theorem cov758 : dfaShardWords suffix758 6 = bucket758 := by decide +kernel
theorem close758 (v : List Int) (hv : v ∈ dfaShardWords suffix758 6) : ClosedSkeleton12 v := by
  rw [cov758] at hv
  simp only [bucket758,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k758_0
  · exact hv.symm ▸ k758_1
  · exact hv.symm ▸ k758_2
  · exact hv.symm ▸ k758_3
  · exact hv.symm ▸ k758_4
  · exact hv.symm ▸ k758_5
  · exact hv.symm ▸ k758_6
  · exact hv.symm ▸ k758_7
  · exact hv.symm ▸ k758_8
  · exact hv.symm ▸ k758_9
  · exact hv.symm ▸ k758_10
  · exact hv.symm ▸ k758_11
  · exact hv.symm ▸ k758_12
  · exact hv.symm ▸ k758_13
  · exact hv.symm ▸ k758_14
  · exact hv.symm ▸ k758_15
  · exact hv.symm ▸ k758_16
#print axioms close758
end AK3.Cost13.Batch
