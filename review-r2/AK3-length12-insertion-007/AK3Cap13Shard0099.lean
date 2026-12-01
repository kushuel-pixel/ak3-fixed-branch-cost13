import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix99 : List Int := [-1,-1,6,-1,-6,-1]
private def w99_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_0 : ClosedSkeleton12 w99_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 28 (by decide +kernel))
private def w99_1 : List Int := [6,-1,6,-1,-6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_1 : ClosedSkeleton12 w99_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_2 : List Int := [1,6,-1,-1,6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_2 : ClosedSkeleton12 w99_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_3 : List Int := [-6,-6,1,6,6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_3 : ClosedSkeleton12 w99_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w99_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 28 (by decide +kernel))
private def w99_4 : List Int := [-6,1,1,1,1,-6,-1,-1,6,-1,-6,-1]
private theorem k99_4 : ClosedSkeleton12 w99_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_5 : List Int := [1,1,-6,1,1,-6,-1,-1,6,-1,-6,-1]
private theorem k99_5 : ClosedSkeleton12 w99_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_6 : List Int := [-6,1,-6,-6,-1,6,-1,-1,6,-1,-6,-1]
private theorem k99_6 : ClosedSkeleton12 w99_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_7 : List Int := [-1,-6,-1,6,-1,6,-1,-1,6,-1,-6,-1]
private theorem k99_7 : ClosedSkeleton12 w99_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_8 : List Int := [-6,1,-6,-6,1,6,-1,-1,6,-1,-6,-1]
private theorem k99_8 : ClosedSkeleton12 w99_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_9 : List Int := [-1,-6,-1,6,1,6,-1,-1,6,-1,-6,-1]
private theorem k99_9 : ClosedSkeleton12 w99_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w99_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w99_9 28 gates3 roots3) links3 (by decide +kernel)))
private def w99_10 : List Int := [6,6,-1,-1,6,6,-1,-1,6,-1,-6,-1]
private theorem k99_10 : ClosedSkeleton12 w99_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_11 : List Int := [-1,6,6,-1,6,6,-1,-1,6,-1,-6,-1]
private theorem k99_11 : ClosedSkeleton12 w99_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket99 : List (List Int) := [w99_0,w99_1,w99_2,w99_3,w99_4,w99_5,w99_6,w99_7,w99_8,w99_9,w99_10,w99_11]
private theorem cov99 : dfaShardWords suffix99 6 = bucket99 := by decide +kernel
theorem close99 (v : List Int) (hv : v ∈ dfaShardWords suffix99 6) : ClosedSkeleton12 v := by
  rw [cov99] at hv
  simp only [bucket99,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k99_0
  · exact hv.symm ▸ k99_1
  · exact hv.symm ▸ k99_2
  · exact hv.symm ▸ k99_3
  · exact hv.symm ▸ k99_4
  · exact hv.symm ▸ k99_5
  · exact hv.symm ▸ k99_6
  · exact hv.symm ▸ k99_7
  · exact hv.symm ▸ k99_8
  · exact hv.symm ▸ k99_9
  · exact hv.symm ▸ k99_10
  · exact hv.symm ▸ k99_11
#print axioms close99
end AK3.Cost13.Batch
