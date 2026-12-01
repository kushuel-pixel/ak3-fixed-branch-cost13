import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix695 : List Int := [6,-1,6,1,-6,-6]
private def w695_0 : List Int := [-1,-1,-6,-6,-1,-1,6,-1,6,1,-6,-6]
private theorem k695_0 : ClosedSkeleton12 w695_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_1 : List Int := [-6,1,-6,-1,-6,-1,6,-1,6,1,-6,-6]
private theorem k695_1 : ClosedSkeleton12 w695_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w695_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w695_1 28 gates3 roots3) links3 (by decide +kernel)))
private def w695_2 : List Int := [6,1,-6,1,-6,-1,6,-1,6,1,-6,-6]
private theorem k695_2 : ClosedSkeleton12 w695_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_2 28 (by decide +kernel))
private def w695_3 : List Int := [-6,-1,-6,-1,6,-1,6,-1,6,1,-6,-6]
private theorem k695_3 : ClosedSkeleton12 w695_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_4 : List Int := [-1,6,1,1,6,-1,6,-1,6,1,-6,-6]
private theorem k695_4 : ClosedSkeleton12 w695_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_5 : List Int := [1,-6,-1,-1,-6,1,6,-1,6,1,-6,-6]
private theorem k695_5 : ClosedSkeleton12 w695_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_6 : List Int := [1,-6,1,1,-6,1,6,-1,6,1,-6,-6]
private theorem k695_6 : ClosedSkeleton12 w695_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w695_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_6 28 (by decide +kernel))
private def w695_7 : List Int := [-6,-1,6,-1,6,1,6,-1,6,1,-6,-6]
private theorem k695_7 : ClosedSkeleton12 w695_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_8 : List Int := [1,6,6,6,6,1,6,-1,6,1,-6,-6]
private theorem k695_8 : ClosedSkeleton12 w695_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_9 : List Int := [6,-1,-6,-6,-1,6,6,-1,6,1,-6,-6]
private theorem k695_9 : ClosedSkeleton12 w695_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_10 : List Int := [6,-1,6,6,-1,6,6,-1,6,1,-6,-6]
private theorem k695_10 : ClosedSkeleton12 w695_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_11 : List Int := [6,1,1,1,1,6,6,-1,6,1,-6,-6]
private theorem k695_11 : ClosedSkeleton12 w695_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_12 : List Int := [-1,-6,1,-6,1,6,6,-1,6,1,-6,-6]
private theorem k695_12 : ClosedSkeleton12 w695_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket695 : List (List Int) := [w695_0,w695_1,w695_2,w695_3,w695_4,w695_5,w695_6,w695_7,w695_8,w695_9,w695_10,w695_11,w695_12]
private theorem cov695 : dfaShardWords suffix695 6 = bucket695 := by decide +kernel
theorem close695 (v : List Int) (hv : v ∈ dfaShardWords suffix695 6) : ClosedSkeleton12 v := by
  rw [cov695] at hv
  simp only [bucket695,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k695_0
  · exact hv.symm ▸ k695_1
  · exact hv.symm ▸ k695_2
  · exact hv.symm ▸ k695_3
  · exact hv.symm ▸ k695_4
  · exact hv.symm ▸ k695_5
  · exact hv.symm ▸ k695_6
  · exact hv.symm ▸ k695_7
  · exact hv.symm ▸ k695_8
  · exact hv.symm ▸ k695_9
  · exact hv.symm ▸ k695_10
  · exact hv.symm ▸ k695_11
  · exact hv.symm ▸ k695_12
#print axioms close695
end AK3.Cost13.Batch
