import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix784 : List Int := [-6,-1,-1,6,-1,6]
private def w784_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,-1,-1,6,-1,6]
private theorem k784_0 : ClosedSkeleton12 w784_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,-1,-1,6,-1,6]
private theorem k784_1 : ClosedSkeleton12 w784_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w784_1 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 28 (by decide +kernel))
private def w784_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,-1,-1,6,-1,6]
private theorem k784_2 : ClosedSkeleton12 w784_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_3 : List Int := [1,1,1,-6,-6,-1,-6,-1,-1,6,-1,6]
private theorem k784_3 : ClosedSkeleton12 w784_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w784_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 28 (by decide +kernel))
private def w784_4 : List Int := [-6,-1,6,1,6,-1,-6,-1,-1,6,-1,6]
private theorem k784_4 : ClosedSkeleton12 w784_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_5 : List Int := [6,6,6,6,1,1,-6,-1,-1,6,-1,6]
private theorem k784_5 : ClosedSkeleton12 w784_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_6 : List Int := [1,6,-1,-1,-6,1,-6,-1,-1,6,-1,6]
private theorem k784_6 : ClosedSkeleton12 w784_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_7 : List Int := [-6,1,-6,1,6,1,-6,-1,-1,6,-1,6]
private theorem k784_7 : ClosedSkeleton12 w784_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_8 : List Int := [6,-1,-1,-1,-1,-6,-6,-1,-1,6,-1,6]
private theorem k784_8 : ClosedSkeleton12 w784_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w784_8 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w784_8 28 (by decide +kernel))
private def w784_9 : List Int := [-1,-6,1,-6,-1,-6,-6,-1,-1,6,-1,6]
private theorem k784_9 : ClosedSkeleton12 w784_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_10 : List Int := [1,6,1,-6,1,-6,-6,-1,-1,6,-1,6]
private theorem k784_10 : ClosedSkeleton12 w784_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w784_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_10 28 (by decide +kernel))
private def w784_11 : List Int := [-6,-6,1,1,-6,-6,-6,-1,-1,6,-1,6]
private theorem k784_11 : ClosedSkeleton12 w784_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_12 : List Int := [6,1,1,-6,-6,-6,-6,-1,-1,6,-1,6]
private theorem k784_12 : ClosedSkeleton12 w784_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket784 : List (List Int) := [w784_0,w784_1,w784_2,w784_3,w784_4,w784_5,w784_6,w784_7,w784_8,w784_9,w784_10,w784_11,w784_12]
private theorem cov784 : dfaShardWords suffix784 6 = bucket784 := by decide +kernel
theorem close784 (v : List Int) (hv : v ∈ dfaShardWords suffix784 6) : ClosedSkeleton12 v := by
  rw [cov784] at hv
  simp only [bucket784,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k784_0
  · exact hv.symm ▸ k784_1
  · exact hv.symm ▸ k784_2
  · exact hv.symm ▸ k784_3
  · exact hv.symm ▸ k784_4
  · exact hv.symm ▸ k784_5
  · exact hv.symm ▸ k784_6
  · exact hv.symm ▸ k784_7
  · exact hv.symm ▸ k784_8
  · exact hv.symm ▸ k784_9
  · exact hv.symm ▸ k784_10
  · exact hv.symm ▸ k784_11
  · exact hv.symm ▸ k784_12
#print axioms close784
end AK3.Cost13.Batch
