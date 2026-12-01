import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix544 : List Int := [1,-6,-1,6,-1,-6]
private def w544_0 : List Int := [1,6,1,1,1,1,1,-6,-1,6,-1,-6]
private theorem k544_0 : ClosedSkeleton12 w544_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_0 28 (by decide +kernel))
private def w544_1 : List Int := [6,1,6,1,1,1,1,-6,-1,6,-1,-6]
private theorem k544_1 : ClosedSkeleton12 w544_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_2 : List Int := [-1,-1,-6,-1,-6,1,1,-6,-1,6,-1,-6]
private theorem k544_2 : ClosedSkeleton12 w544_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_3 : List Int := [-1,-1,-6,1,-6,1,1,-6,-1,6,-1,-6]
private theorem k544_3 : ClosedSkeleton12 w544_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w544_3 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w544_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_3 28 (by decide +kernel))
private def w544_4 : List Int := [-6,-6,-6,1,6,1,1,-6,-1,6,-1,-6]
private theorem k544_4 : ClosedSkeleton12 w544_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_5 : List Int := [6,6,6,1,6,1,1,-6,-1,6,-1,-6]
private theorem k544_5 : ClosedSkeleton12 w544_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_6 : List Int := [1,-6,-1,6,6,1,1,-6,-1,6,-1,-6]
private theorem k544_6 : ClosedSkeleton12 w544_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_7 : List Int := [1,-6,1,6,6,1,1,-6,-1,6,-1,-6]
private theorem k544_7 : ClosedSkeleton12 w544_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w544_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_7 28 (by decide +kernel))
private def w544_8 : List Int := [-6,-1,-1,-6,1,-6,1,-6,-1,6,-1,-6]
private theorem k544_8 : ClosedSkeleton12 w544_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_8 28 (by decide +kernel))
private def w544_9 : List Int := [6,-1,-6,-1,-6,-6,1,-6,-1,6,-1,-6]
private theorem k544_9 : ClosedSkeleton12 w544_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_10 : List Int := [6,-1,6,-1,-6,-6,1,-6,-1,6,-1,-6]
private theorem k544_10 : ClosedSkeleton12 w544_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_11 : List Int := [6,1,1,-6,-1,6,1,-6,-1,6,-1,-6]
private theorem k544_11 : ClosedSkeleton12 w544_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_12 : List Int := [6,1,1,6,-1,6,1,-6,-1,6,-1,-6]
private theorem k544_12 : ClosedSkeleton12 w544_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w544_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_12 28 (by decide +kernel))
private def w544_13 : List Int := [6,6,6,6,1,6,1,-6,-1,6,-1,-6]
private theorem k544_13 : ClosedSkeleton12 w544_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_14 : List Int := [-6,1,-6,1,6,6,1,-6,-1,6,-1,-6]
private theorem k544_14 : ClosedSkeleton12 w544_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket544 : List (List Int) := [w544_0,w544_1,w544_2,w544_3,w544_4,w544_5,w544_6,w544_7,w544_8,w544_9,w544_10,w544_11,w544_12,w544_13,w544_14]
private theorem cov544 : dfaShardWords suffix544 6 = bucket544 := by decide +kernel
theorem close544 (v : List Int) (hv : v ∈ dfaShardWords suffix544 6) : ClosedSkeleton12 v := by
  rw [cov544] at hv
  simp only [bucket544,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k544_0
  · exact hv.symm ▸ k544_1
  · exact hv.symm ▸ k544_2
  · exact hv.symm ▸ k544_3
  · exact hv.symm ▸ k544_4
  · exact hv.symm ▸ k544_5
  · exact hv.symm ▸ k544_6
  · exact hv.symm ▸ k544_7
  · exact hv.symm ▸ k544_8
  · exact hv.symm ▸ k544_9
  · exact hv.symm ▸ k544_10
  · exact hv.symm ▸ k544_11
  · exact hv.symm ▸ k544_12
  · exact hv.symm ▸ k544_13
  · exact hv.symm ▸ k544_14
#print axioms close544
end AK3.Cost13.Batch
