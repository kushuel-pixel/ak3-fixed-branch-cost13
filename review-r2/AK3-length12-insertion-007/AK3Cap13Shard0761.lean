import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix761 : List Int := [-6,-6,-1,-6,-1,6]
private def w761_0 : List Int := [-1,-1,-6,-1,-1,-1,-6,-6,-1,-6,-1,6]
private theorem k761_0 : ClosedSkeleton12 w761_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_1 : List Int := [1,1,1,1,-6,-1,-6,-6,-1,-6,-1,6]
private theorem k761_1 : ClosedSkeleton12 w761_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w761_1 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_1 28 (by decide +kernel))
private def w761_2 : List Int := [-1,-1,-6,1,1,1,-6,-6,-1,-6,-1,6]
private theorem k761_2 : ClosedSkeleton12 w761_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w761_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_2 28 (by decide +kernel))
private def w761_3 : List Int := [1,1,1,1,-6,1,-6,-6,-1,-6,-1,6]
private theorem k761_3 : ClosedSkeleton12 w761_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_4 : List Int := [-1,-6,-6,-6,-1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_4 : ClosedSkeleton12 w761_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_5 : List Int := [6,6,-1,6,-1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_5 : ClosedSkeleton12 w761_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_6 : List Int := [-1,6,6,6,-1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_6 : ClosedSkeleton12 w761_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_6 28 (by decide +kernel))
private def w761_7 : List Int := [-6,-1,6,1,1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_7 : ClosedSkeleton12 w761_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_8 : List Int := [1,-6,-1,-6,-6,-6,-6,-6,-1,-6,-1,6]
private theorem k761_8 : ClosedSkeleton12 w761_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_9 : List Int := [1,-6,1,-6,-6,-6,-6,-6,-1,-6,-1,6]
private theorem k761_9 : ClosedSkeleton12 w761_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket761 : List (List Int) := [w761_0,w761_1,w761_2,w761_3,w761_4,w761_5,w761_6,w761_7,w761_8,w761_9]
private theorem cov761 : dfaShardWords suffix761 6 = bucket761 := by decide +kernel
theorem close761 (v : List Int) (hv : v ∈ dfaShardWords suffix761 6) : ClosedSkeleton12 v := by
  rw [cov761] at hv
  simp only [bucket761,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k761_0
  · exact hv.symm ▸ k761_1
  · exact hv.symm ▸ k761_2
  · exact hv.symm ▸ k761_3
  · exact hv.symm ▸ k761_4
  · exact hv.symm ▸ k761_5
  · exact hv.symm ▸ k761_6
  · exact hv.symm ▸ k761_7
  · exact hv.symm ▸ k761_8
  · exact hv.symm ▸ k761_9
#print axioms close761
end AK3.Cost13.Batch
