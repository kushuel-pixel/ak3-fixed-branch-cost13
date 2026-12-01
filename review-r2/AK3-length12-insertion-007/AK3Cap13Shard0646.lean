import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix646 : List Int := [1,6,6,6,1,-6]
private def w646_0 : List Int := [1,6,-1,-6,1,1,1,6,6,6,1,-6]
private theorem k646_0 : ClosedSkeleton12 w646_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_1 : List Int := [6,6,1,1,-6,1,1,6,6,6,1,-6]
private theorem k646_1 : ClosedSkeleton12 w646_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_2 : List Int := [-1,-1,-1,-1,6,1,1,6,6,6,1,-6]
private theorem k646_2 : ClosedSkeleton12 w646_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_3 : List Int := [-6,1,1,6,6,1,1,6,6,6,1,-6]
private theorem k646_3 : ClosedSkeleton12 w646_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w646_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_3 28 (by decide +kernel))
private def w646_4 : List Int := [-6,-1,-6,-1,-1,-6,1,6,6,6,1,-6]
private theorem k646_4 : ClosedSkeleton12 w646_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 28 (by decide +kernel))
private def w646_5 : List Int := [6,6,-1,-6,1,-6,1,6,6,6,1,-6]
private theorem k646_5 : ClosedSkeleton12 w646_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_6 : List Int := [1,1,6,1,-6,-6,1,6,6,6,1,-6]
private theorem k646_6 : ClosedSkeleton12 w646_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_7 : List Int := [-1,6,1,-6,-6,-6,1,6,6,6,1,-6]
private theorem k646_7 : ClosedSkeleton12 w646_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_8 : List Int := [-6,-1,-6,-1,-1,6,1,6,6,6,1,-6]
private theorem k646_8 : ClosedSkeleton12 w646_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w646_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_8 28 (by decide +kernel))
private def w646_9 : List Int := [6,6,-1,-6,1,6,1,6,6,6,1,-6]
private theorem k646_9 : ClosedSkeleton12 w646_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_10 : List Int := [1,1,6,1,6,6,1,6,6,6,1,-6]
private theorem k646_10 : ClosedSkeleton12 w646_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_11 : List Int := [-1,6,1,6,6,6,1,6,6,6,1,-6]
private theorem k646_11 : ClosedSkeleton12 w646_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w646_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_11 28 (by decide +kernel))
def bucket646 : List (List Int) := [w646_0,w646_1,w646_2,w646_3,w646_4,w646_5,w646_6,w646_7,w646_8,w646_9,w646_10,w646_11]
private theorem cov646 : dfaShardWords suffix646 6 = bucket646 := by decide +kernel
theorem close646 (v : List Int) (hv : v ∈ dfaShardWords suffix646 6) : ClosedSkeleton12 v := by
  rw [cov646] at hv
  simp only [bucket646,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k646_0
  · exact hv.symm ▸ k646_1
  · exact hv.symm ▸ k646_2
  · exact hv.symm ▸ k646_3
  · exact hv.symm ▸ k646_4
  · exact hv.symm ▸ k646_5
  · exact hv.symm ▸ k646_6
  · exact hv.symm ▸ k646_7
  · exact hv.symm ▸ k646_8
  · exact hv.symm ▸ k646_9
  · exact hv.symm ▸ k646_10
  · exact hv.symm ▸ k646_11
#print axioms close646
end AK3.Cost13.Batch
