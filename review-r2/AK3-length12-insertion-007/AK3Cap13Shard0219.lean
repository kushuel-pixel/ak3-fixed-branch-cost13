import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix219 : List Int := [-1,-6,-1,6,6,-1]
private def w219_0 : List Int := [6,-1,-1,6,-1,-1,-1,-6,-1,6,6,-1]
private theorem k219_0 : ClosedSkeleton12 w219_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_1 : List Int := [1,-6,-1,-1,-6,-1,-1,-6,-1,6,6,-1]
private theorem k219_1 : ClosedSkeleton12 w219_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_2 : List Int := [1,-6,1,1,-6,-1,-1,-6,-1,6,6,-1]
private theorem k219_2 : ClosedSkeleton12 w219_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_3 : List Int := [-6,-1,6,-1,6,-1,-1,-6,-1,6,6,-1]
private theorem k219_3 : ClosedSkeleton12 w219_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_4 : List Int := [1,6,6,6,6,-1,-1,-6,-1,6,6,-1]
private theorem k219_4 : ClosedSkeleton12 w219_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_5 : List Int := [-1,-6,-1,-6,-1,-6,-1,-6,-1,6,6,-1]
private theorem k219_5 : ClosedSkeleton12 w219_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_6 : List Int := [-6,1,6,6,-1,-6,-1,-6,-1,6,6,-1]
private theorem k219_6 : ClosedSkeleton12 w219_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_7 : List Int := [1,6,1,6,1,-6,-1,-6,-1,6,6,-1]
private theorem k219_7 : ClosedSkeleton12 w219_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w219_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_7 28 (by decide +kernel))
private def w219_8 : List Int := [6,1,6,6,1,-6,-1,-6,-1,6,6,-1]
private theorem k219_8 : ClosedSkeleton12 w219_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_9 : List Int := [-1,-6,-6,-1,-6,-6,-1,-6,-1,6,6,-1]
private theorem k219_9 : ClosedSkeleton12 w219_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w219_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w219_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_9 28 (by decide +kernel))
private def w219_10 : List Int := [-6,-1,6,6,-1,6,-1,-6,-1,6,6,-1]
private theorem k219_10 : ClosedSkeleton12 w219_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_10 28 (by decide +kernel))
private def w219_11 : List Int := [1,1,6,1,1,6,-1,-6,-1,6,6,-1]
private theorem k219_11 : ClosedSkeleton12 w219_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w219_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 28 (by decide +kernel))
private def w219_12 : List Int := [-1,6,1,-6,1,6,-1,-6,-1,6,6,-1]
private theorem k219_12 : ClosedSkeleton12 w219_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_13 : List Int := [-1,6,1,6,1,6,-1,-6,-1,6,6,-1]
private theorem k219_13 : ClosedSkeleton12 w219_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket219 : List (List Int) := [w219_0,w219_1,w219_2,w219_3,w219_4,w219_5,w219_6,w219_7,w219_8,w219_9,w219_10,w219_11,w219_12,w219_13]
private theorem cov219 : dfaShardWords suffix219 6 = bucket219 := by decide +kernel
theorem close219 (v : List Int) (hv : v ∈ dfaShardWords suffix219 6) : ClosedSkeleton12 v := by
  rw [cov219] at hv
  simp only [bucket219,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k219_0
  · exact hv.symm ▸ k219_1
  · exact hv.symm ▸ k219_2
  · exact hv.symm ▸ k219_3
  · exact hv.symm ▸ k219_4
  · exact hv.symm ▸ k219_5
  · exact hv.symm ▸ k219_6
  · exact hv.symm ▸ k219_7
  · exact hv.symm ▸ k219_8
  · exact hv.symm ▸ k219_9
  · exact hv.symm ▸ k219_10
  · exact hv.symm ▸ k219_11
  · exact hv.symm ▸ k219_12
  · exact hv.symm ▸ k219_13
#print axioms close219
end AK3.Cost13.Batch
