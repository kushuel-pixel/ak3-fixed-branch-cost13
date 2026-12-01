import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix527 : List Int := [-6,-6,1,-6,-1,-6]
private def w527_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,1,-6,-1,-6]
private theorem k527_0 : ClosedSkeleton12 w527_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,1,-6,-1,-6]
private theorem k527_1 : ClosedSkeleton12 w527_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w527_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 28 (by decide +kernel))
private def w527_2 : List Int := [-1,6,6,1,6,-1,-6,-6,1,-6,-1,-6]
private theorem k527_2 : ClosedSkeleton12 w527_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_3 : List Int := [-1,-6,1,6,1,1,-6,-6,1,-6,-1,-6]
private theorem k527_3 : ClosedSkeleton12 w527_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w527_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 28 (by decide +kernel))
private def w527_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,1,-6,-1,-6]
private theorem k527_4 : ClosedSkeleton12 w527_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_5 : List Int := [1,6,6,-1,6,1,-6,-6,1,-6,-1,-6]
private theorem k527_5 : ClosedSkeleton12 w527_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_6 : List Int := [1,6,6,1,6,1,-6,-6,1,-6,-1,-6]
private theorem k527_6 : ClosedSkeleton12 w527_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_7 : List Int := [-1,-1,6,6,6,1,-6,-6,1,-6,-1,-6]
private theorem k527_7 : ClosedSkeleton12 w527_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w527_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 28 (by decide +kernel))
private def w527_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,1,-6,-1,-6]
private theorem k527_8 : ClosedSkeleton12 w527_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w527_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w527_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w527_8 28 gates3 roots3) links3 (by decide +kernel)))
private def w527_9 : List Int := [-1,6,1,1,1,-6,-6,-6,1,-6,-1,-6]
private theorem k527_9 : ClosedSkeleton12 w527_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket527 : List (List Int) := [w527_0,w527_1,w527_2,w527_3,w527_4,w527_5,w527_6,w527_7,w527_8,w527_9]
private theorem cov527 : dfaShardWords suffix527 6 = bucket527 := by decide +kernel
theorem close527 (v : List Int) (hv : v ∈ dfaShardWords suffix527 6) : ClosedSkeleton12 v := by
  rw [cov527] at hv
  simp only [bucket527,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k527_0
  · exact hv.symm ▸ k527_1
  · exact hv.symm ▸ k527_2
  · exact hv.symm ▸ k527_3
  · exact hv.symm ▸ k527_4
  · exact hv.symm ▸ k527_5
  · exact hv.symm ▸ k527_6
  · exact hv.symm ▸ k527_7
  · exact hv.symm ▸ k527_8
  · exact hv.symm ▸ k527_9
#print axioms close527
end AK3.Cost13.Batch
