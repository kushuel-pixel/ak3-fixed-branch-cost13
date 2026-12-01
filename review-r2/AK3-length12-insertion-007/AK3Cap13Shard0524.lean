import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix524 : List Int := [6,1,1,-6,-1,-6]
private def w524_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,1,-6,-1,-6]
private theorem k524_0 : ClosedSkeleton12 w524_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_1 : List Int := [-1,-6,1,1,-6,-1,6,1,1,-6,-1,-6]
private theorem k524_1 : ClosedSkeleton12 w524_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_2 : List Int := [-6,1,6,-1,6,-1,6,1,1,-6,-1,-6]
private theorem k524_2 : ClosedSkeleton12 w524_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_3 : List Int := [-6,1,6,1,6,-1,6,1,1,-6,-1,-6]
private theorem k524_3 : ClosedSkeleton12 w524_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w524_3 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 28 (by decide +kernel))
private def w524_4 : List Int := [6,6,1,6,6,-1,6,1,1,-6,-1,-6]
private theorem k524_4 : ClosedSkeleton12 w524_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_5 : List Int := [-6,-1,-1,-6,1,1,6,1,1,-6,-1,-6]
private theorem k524_5 : ClosedSkeleton12 w524_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_5 28 (by decide +kernel))
private def w524_6 : List Int := [6,-1,-6,-1,-6,1,6,1,1,-6,-1,-6]
private theorem k524_6 : ClosedSkeleton12 w524_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_7 : List Int := [6,-1,6,-1,-6,1,6,1,1,-6,-1,-6]
private theorem k524_7 : ClosedSkeleton12 w524_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_8 : List Int := [1,6,-1,-1,6,1,6,1,1,-6,-1,-6]
private theorem k524_8 : ClosedSkeleton12 w524_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w524_8 28 gates3 roots3) links3 (by decide +kernel)))
private def w524_9 : List Int := [-6,-6,1,6,6,1,6,1,1,-6,-1,-6]
private theorem k524_9 : ClosedSkeleton12 w524_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_10 : List Int := [1,-6,-1,-6,-1,6,6,1,1,-6,-1,-6]
private theorem k524_10 : ClosedSkeleton12 w524_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_11 : List Int := [1,-6,1,-6,-1,6,6,1,1,-6,-1,-6]
private theorem k524_11 : ClosedSkeleton12 w524_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_12 : List Int := [-1,-1,6,1,1,6,6,1,1,-6,-1,-6]
private theorem k524_12 : ClosedSkeleton12 w524_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w524_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_12 28 (by decide +kernel))
private def w524_13 : List Int := [6,1,-6,-6,1,6,6,1,1,-6,-1,-6]
private theorem k524_13 : ClosedSkeleton12 w524_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_14 : List Int := [-1,-6,-6,-1,6,6,6,1,1,-6,-1,-6]
private theorem k524_14 : ClosedSkeleton12 w524_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w524_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_14 28 (by decide +kernel))
def bucket524 : List (List Int) := [w524_0,w524_1,w524_2,w524_3,w524_4,w524_5,w524_6,w524_7,w524_8,w524_9,w524_10,w524_11,w524_12,w524_13,w524_14]
private theorem cov524 : dfaShardWords suffix524 6 = bucket524 := by decide +kernel
theorem close524 (v : List Int) (hv : v ∈ dfaShardWords suffix524 6) : ClosedSkeleton12 v := by
  rw [cov524] at hv
  simp only [bucket524,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k524_0
  · exact hv.symm ▸ k524_1
  · exact hv.symm ▸ k524_2
  · exact hv.symm ▸ k524_3
  · exact hv.symm ▸ k524_4
  · exact hv.symm ▸ k524_5
  · exact hv.symm ▸ k524_6
  · exact hv.symm ▸ k524_7
  · exact hv.symm ▸ k524_8
  · exact hv.symm ▸ k524_9
  · exact hv.symm ▸ k524_10
  · exact hv.symm ▸ k524_11
  · exact hv.symm ▸ k524_12
  · exact hv.symm ▸ k524_13
  · exact hv.symm ▸ k524_14
#print axioms close524
end AK3.Cost13.Batch
