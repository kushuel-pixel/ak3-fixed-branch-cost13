import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix791 : List Int := [6,6,-1,6,-1,6]
private def w791_0 : List Int := [1,-6,-1,-6,-1,-1,6,6,-1,6,-1,6]
private theorem k791_0 : ClosedSkeleton12 w791_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_1 : List Int := [1,-6,1,-6,-1,-1,6,6,-1,6,-1,6]
private theorem k791_1 : ClosedSkeleton12 w791_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_2 : List Int := [-1,-6,-6,-1,6,-1,6,6,-1,6,-1,6]
private theorem k791_2 : ClosedSkeleton12 w791_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w791_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_2 28 (by decide +kernel))
private def w791_3 : List Int := [-1,6,-1,6,1,1,6,6,-1,6,-1,6]
private theorem k791_3 : ClosedSkeleton12 w791_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_4 : List Int := [1,6,6,-1,-6,1,6,6,-1,6,-1,6]
private theorem k791_4 : ClosedSkeleton12 w791_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w791_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w791_4 28 gates3 roots3) links3 (by decide +kernel)))
private def w791_5 : List Int := [1,6,6,1,-6,1,6,6,-1,6,-1,6]
private theorem k791_5 : ClosedSkeleton12 w791_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_6 : List Int := [1,1,1,1,6,1,6,6,-1,6,-1,6]
private theorem k791_6 : ClosedSkeleton12 w791_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_7 : List Int := [-6,-6,-1,-6,-1,6,6,6,-1,6,-1,6]
private theorem k791_7 : ClosedSkeleton12 w791_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 28 (by decide +kernel))
private def w791_8 : List Int := [-6,-6,-1,6,-1,6,6,6,-1,6,-1,6]
private theorem k791_8 : ClosedSkeleton12 w791_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_9 : List Int := [6,-1,-6,1,1,6,6,6,-1,6,-1,6]
private theorem k791_9 : ClosedSkeleton12 w791_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_10 : List Int := [6,-1,6,1,1,6,6,6,-1,6,-1,6]
private theorem k791_10 : ClosedSkeleton12 w791_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_11 : List Int := [-1,-1,-1,6,1,6,6,6,-1,6,-1,6]
private theorem k791_11 : ClosedSkeleton12 w791_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_12 : List Int := [1,1,1,6,1,6,6,6,-1,6,-1,6]
private theorem k791_12 : ClosedSkeleton12 w791_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_13 : List Int := [1,6,1,6,6,6,6,6,-1,6,-1,6]
private theorem k791_13 : ClosedSkeleton12 w791_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w791_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_13 28 (by decide +kernel))
private def w791_14 : List Int := [6,1,6,6,6,6,6,6,-1,6,-1,6]
private theorem k791_14 : ClosedSkeleton12 w791_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket791 : List (List Int) := [w791_0,w791_1,w791_2,w791_3,w791_4,w791_5,w791_6,w791_7,w791_8,w791_9,w791_10,w791_11,w791_12,w791_13,w791_14]
private theorem cov791 : dfaShardWords suffix791 6 = bucket791 := by decide +kernel
theorem close791 (v : List Int) (hv : v ∈ dfaShardWords suffix791 6) : ClosedSkeleton12 v := by
  rw [cov791] at hv
  simp only [bucket791,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k791_0
  · exact hv.symm ▸ k791_1
  · exact hv.symm ▸ k791_2
  · exact hv.symm ▸ k791_3
  · exact hv.symm ▸ k791_4
  · exact hv.symm ▸ k791_5
  · exact hv.symm ▸ k791_6
  · exact hv.symm ▸ k791_7
  · exact hv.symm ▸ k791_8
  · exact hv.symm ▸ k791_9
  · exact hv.symm ▸ k791_10
  · exact hv.symm ▸ k791_11
  · exact hv.symm ▸ k791_12
  · exact hv.symm ▸ k791_13
  · exact hv.symm ▸ k791_14
#print axioms close791
end AK3.Cost13.Batch
