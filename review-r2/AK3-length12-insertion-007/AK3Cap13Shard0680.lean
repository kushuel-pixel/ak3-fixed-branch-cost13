import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix680 : List Int := [-6,-6,1,1,-6,-6]
private def w680_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,-6,1,1,-6,-6]
private theorem k680_0 : ClosedSkeleton12 w680_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_1 : List Int := [-6,-6,-1,6,-1,-1,-6,-6,1,1,-6,-6]
private theorem k680_1 : ClosedSkeleton12 w680_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_2 : List Int := [-1,-1,6,1,-6,-1,-6,-6,1,1,-6,-6]
private theorem k680_2 : ClosedSkeleton12 w680_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_3 : List Int := [6,1,-6,-6,-6,-1,-6,-6,1,1,-6,-6]
private theorem k680_3 : ClosedSkeleton12 w680_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w680_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w680_3 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w680_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_3 28 (by decide +kernel))
private def w680_4 : List Int := [1,6,1,6,6,-1,-6,-6,1,1,-6,-6]
private theorem k680_4 : ClosedSkeleton12 w680_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_5 : List Int := [6,1,6,6,6,-1,-6,-6,1,1,-6,-6]
private theorem k680_5 : ClosedSkeleton12 w680_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_6 : List Int := [6,-1,-6,-6,-6,1,-6,-6,1,1,-6,-6]
private theorem k680_6 : ClosedSkeleton12 w680_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 28 (by decide +kernel))
private def w680_7 : List Int := [6,-1,6,6,6,1,-6,-6,1,1,-6,-6]
private theorem k680_7 : ClosedSkeleton12 w680_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_8 : List Int := [6,6,-1,-1,-1,-6,-6,-6,1,1,-6,-6]
private theorem k680_8 : ClosedSkeleton12 w680_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 28 (by decide +kernel))
private def w680_9 : List Int := [-1,6,6,-1,-1,-6,-6,-6,1,1,-6,-6]
private theorem k680_9 : ClosedSkeleton12 w680_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_10 : List Int := [6,6,1,1,1,-6,-6,-6,1,1,-6,-6]
private theorem k680_10 : ClosedSkeleton12 w680_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_11 : List Int := [1,1,6,6,1,-6,-6,-6,1,1,-6,-6]
private theorem k680_11 : ClosedSkeleton12 w680_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_12 : List Int := [-6,-1,6,1,-6,-6,-6,-6,1,1,-6,-6]
private theorem k680_12 : ClosedSkeleton12 w680_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w680_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_12 28 (by decide +kernel))
def bucket680 : List (List Int) := [w680_0,w680_1,w680_2,w680_3,w680_4,w680_5,w680_6,w680_7,w680_8,w680_9,w680_10,w680_11,w680_12]
private theorem cov680 : dfaShardWords suffix680 6 = bucket680 := by decide +kernel
theorem close680 (v : List Int) (hv : v ∈ dfaShardWords suffix680 6) : ClosedSkeleton12 v := by
  rw [cov680] at hv
  simp only [bucket680,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k680_0
  · exact hv.symm ▸ k680_1
  · exact hv.symm ▸ k680_2
  · exact hv.symm ▸ k680_3
  · exact hv.symm ▸ k680_4
  · exact hv.symm ▸ k680_5
  · exact hv.symm ▸ k680_6
  · exact hv.symm ▸ k680_7
  · exact hv.symm ▸ k680_8
  · exact hv.symm ▸ k680_9
  · exact hv.symm ▸ k680_10
  · exact hv.symm ▸ k680_11
  · exact hv.symm ▸ k680_12
#print axioms close680
end AK3.Cost13.Batch
