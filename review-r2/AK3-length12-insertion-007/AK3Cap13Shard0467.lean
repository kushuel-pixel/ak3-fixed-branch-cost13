import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix467 : List Int := [6,6,-1,6,6,1]
private def w467_0 : List Int := [6,1,-6,-1,-1,-1,6,6,-1,6,6,1]
private theorem k467_0 : ClosedSkeleton12 w467_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_1 : List Int := [6,6,1,-6,-1,-1,6,6,-1,6,6,1]
private theorem k467_1 : ClosedSkeleton12 w467_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_2 : List Int := [1,1,6,-1,-6,-1,6,6,-1,6,6,1]
private theorem k467_2 : ClosedSkeleton12 w467_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_3 : List Int := [1,6,-1,-6,-6,-1,6,6,-1,6,6,1]
private theorem k467_3 : ClosedSkeleton12 w467_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_4 : List Int := [-1,-1,6,-1,6,-1,6,6,-1,6,6,1]
private theorem k467_4 : ClosedSkeleton12 w467_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_5 : List Int := [-1,6,-1,6,6,-1,6,6,-1,6,6,1]
private theorem k467_5 : ClosedSkeleton12 w467_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_6 : List Int := [6,1,-6,1,1,1,6,6,-1,6,6,1]
private theorem k467_6 : ClosedSkeleton12 w467_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_6 28 (by decide +kernel))
private def w467_7 : List Int := [1,1,-6,-1,-6,1,6,6,-1,6,6,1]
private theorem k467_7 : ClosedSkeleton12 w467_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w467_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_7 28 (by decide +kernel))
private def w467_8 : List Int := [-1,-6,-1,6,6,1,6,6,-1,6,6,1]
private theorem k467_8 : ClosedSkeleton12 w467_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_9 : List Int := [1,-6,-6,-1,-1,6,6,6,-1,6,6,1]
private theorem k467_9 : ClosedSkeleton12 w467_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w467_10 : List Int := [-1,-1,-6,-6,1,6,6,6,-1,6,6,1]
private theorem k467_10 : ClosedSkeleton12 w467_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w467_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w467_10 28 (by decide +kernel))
private def w467_11 : List Int := [6,-1,-6,-1,6,6,6,6,-1,6,6,1]
private theorem k467_11 : ClosedSkeleton12 w467_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w467_11 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w467_11 28 (by decide +kernel))
private def w467_12 : List Int := [6,-1,6,-1,6,6,6,6,-1,6,6,1]
private theorem k467_12 : ClosedSkeleton12 w467_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket467 : List (List Int) := [w467_0,w467_1,w467_2,w467_3,w467_4,w467_5,w467_6,w467_7,w467_8,w467_9,w467_10,w467_11,w467_12]
private theorem cov467 : dfaShardWords suffix467 6 = bucket467 := by decide +kernel
theorem close467 (v : List Int) (hv : v ∈ dfaShardWords suffix467 6) : ClosedSkeleton12 v := by
  rw [cov467] at hv
  simp only [bucket467,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k467_0
  · exact hv.symm ▸ k467_1
  · exact hv.symm ▸ k467_2
  · exact hv.symm ▸ k467_3
  · exact hv.symm ▸ k467_4
  · exact hv.symm ▸ k467_5
  · exact hv.symm ▸ k467_6
  · exact hv.symm ▸ k467_7
  · exact hv.symm ▸ k467_8
  · exact hv.symm ▸ k467_9
  · exact hv.symm ▸ k467_10
  · exact hv.symm ▸ k467_11
  · exact hv.symm ▸ k467_12
#print axioms close467
end AK3.Cost13.Batch
