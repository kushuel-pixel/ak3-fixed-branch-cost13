import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix823 : List Int := [-6,1,-6,1,1,6]
private def w823_0 : List Int := [1,1,6,-1,-1,-1,-6,1,-6,1,1,6]
private theorem k823_0 : ClosedSkeleton12 w823_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_1 : List Int := [1,6,-1,-6,-1,-1,-6,1,-6,1,1,6]
private theorem k823_1 : ClosedSkeleton12 w823_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_2 : List Int := [-1,-6,-6,1,-6,-1,-6,1,-6,1,1,6]
private theorem k823_2 : ClosedSkeleton12 w823_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_3 : List Int := [-1,-6,-6,1,6,-1,-6,1,-6,1,1,6]
private theorem k823_3 : ClosedSkeleton12 w823_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_4 : List Int := [1,1,6,1,1,1,-6,1,-6,1,1,6]
private theorem k823_4 : ClosedSkeleton12 w823_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w823_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w823_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w823_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w823_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w823_4 28 (by decide +kernel))
private def w823_5 : List Int := [-1,6,1,-6,1,1,-6,1,-6,1,1,6]
private theorem k823_5 : ClosedSkeleton12 w823_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_6 : List Int := [-1,6,1,6,1,1,-6,1,-6,1,1,6]
private theorem k823_6 : ClosedSkeleton12 w823_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_7 : List Int := [1,-6,-6,-1,-6,1,-6,1,-6,1,1,6]
private theorem k823_7 : ClosedSkeleton12 w823_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_8 : List Int := [-1,-6,-1,-1,-1,-6,-6,1,-6,1,1,6]
private theorem k823_8 : ClosedSkeleton12 w823_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_9 : List Int := [-1,-1,-1,-6,-1,-6,-6,1,-6,1,1,6]
private theorem k823_9 : ClosedSkeleton12 w823_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w823_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 28 (by decide +kernel))
private def w823_10 : List Int := [1,1,1,-6,-1,-6,-6,1,-6,1,1,6]
private theorem k823_10 : ClosedSkeleton12 w823_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_11 : List Int := [-1,-6,1,1,1,-6,-6,1,-6,1,1,6]
private theorem k823_11 : ClosedSkeleton12 w823_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_12 : List Int := [-6,-6,-6,-1,-6,-6,-6,1,-6,1,1,6]
private theorem k823_12 : ClosedSkeleton12 w823_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_13 : List Int := [6,6,6,-1,-6,-6,-6,1,-6,1,1,6]
private theorem k823_13 : ClosedSkeleton12 w823_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_14 : List Int := [-6,-1,-6,-6,-6,-6,-6,1,-6,1,1,6]
private theorem k823_14 : ClosedSkeleton12 w823_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket823 : List (List Int) := [w823_0,w823_1,w823_2,w823_3,w823_4,w823_5,w823_6,w823_7,w823_8,w823_9,w823_10,w823_11,w823_12,w823_13,w823_14]
private theorem cov823 : dfaShardWords suffix823 6 = bucket823 := by decide +kernel
theorem close823 (v : List Int) (hv : v ∈ dfaShardWords suffix823 6) : ClosedSkeleton12 v := by
  rw [cov823] at hv
  simp only [bucket823,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k823_0
  · exact hv.symm ▸ k823_1
  · exact hv.symm ▸ k823_2
  · exact hv.symm ▸ k823_3
  · exact hv.symm ▸ k823_4
  · exact hv.symm ▸ k823_5
  · exact hv.symm ▸ k823_6
  · exact hv.symm ▸ k823_7
  · exact hv.symm ▸ k823_8
  · exact hv.symm ▸ k823_9
  · exact hv.symm ▸ k823_10
  · exact hv.symm ▸ k823_11
  · exact hv.symm ▸ k823_12
  · exact hv.symm ▸ k823_13
  · exact hv.symm ▸ k823_14
#print axioms close823
end AK3.Cost13.Batch
