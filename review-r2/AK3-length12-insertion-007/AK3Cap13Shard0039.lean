import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix39 : List Int := [-1,-6,1,-6,-1,-1]
private def w39_0 : List Int := [-1,6,-1,-6,-1,-1,-1,-6,1,-6,-1,-1]
private theorem k39_0 : ClosedSkeleton12 w39_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_1 : List Int := [1,6,-1,6,-1,-1,-1,-6,1,-6,-1,-1]
private theorem k39_1 : ClosedSkeleton12 w39_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_2 : List Int := [-6,-6,-1,-1,-6,-1,-1,-6,1,-6,-1,-1]
private theorem k39_2 : ClosedSkeleton12 w39_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w39_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_2 28 (by decide +kernel))
private def w39_3 : List Int := [1,-6,-6,1,6,-1,-1,-6,1,-6,-1,-1]
private theorem k39_3 : ClosedSkeleton12 w39_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w39_3 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 28 (by decide +kernel))
private def w39_4 : List Int := [6,-1,-1,6,6,-1,-1,-6,1,-6,-1,-1]
private theorem k39_4 : ClosedSkeleton12 w39_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_5 : List Int := [-1,-1,-1,-6,1,-6,-1,-6,1,-6,-1,-1]
private theorem k39_5 : ClosedSkeleton12 w39_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_6 : List Int := [1,1,1,-6,1,-6,-1,-6,1,-6,-1,-1]
private theorem k39_6 : ClosedSkeleton12 w39_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w39_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_6 28 (by decide +kernel))
private def w39_7 : List Int := [-6,1,-6,-6,-6,-6,-1,-6,1,-6,-1,-1]
private theorem k39_7 : ClosedSkeleton12 w39_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_8 : List Int := [-6,1,6,-1,-1,6,-1,-6,1,-6,-1,-1]
private theorem k39_8 : ClosedSkeleton12 w39_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_9 : List Int := [6,6,1,6,-1,6,-1,-6,1,-6,-1,-1]
private theorem k39_9 : ClosedSkeleton12 w39_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_10 : List Int := [-6,1,6,1,1,6,-1,-6,1,-6,-1,-1]
private theorem k39_10 : ClosedSkeleton12 w39_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_11 : List Int := [6,6,1,6,1,6,-1,-6,1,-6,-1,-1]
private theorem k39_11 : ClosedSkeleton12 w39_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_12 : List Int := [1,1,-6,-1,6,6,-1,-6,1,-6,-1,-1]
private theorem k39_12 : ClosedSkeleton12 w39_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket39 : List (List Int) := [w39_0,w39_1,w39_2,w39_3,w39_4,w39_5,w39_6,w39_7,w39_8,w39_9,w39_10,w39_11,w39_12]
private theorem cov39 : dfaShardWords suffix39 6 = bucket39 := by decide +kernel
theorem close39 (v : List Int) (hv : v ∈ dfaShardWords suffix39 6) : ClosedSkeleton12 v := by
  rw [cov39] at hv
  simp only [bucket39,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k39_0
  · exact hv.symm ▸ k39_1
  · exact hv.symm ▸ k39_2
  · exact hv.symm ▸ k39_3
  · exact hv.symm ▸ k39_4
  · exact hv.symm ▸ k39_5
  · exact hv.symm ▸ k39_6
  · exact hv.symm ▸ k39_7
  · exact hv.symm ▸ k39_8
  · exact hv.symm ▸ k39_9
  · exact hv.symm ▸ k39_10
  · exact hv.symm ▸ k39_11
  · exact hv.symm ▸ k39_12
#print axioms close39
end AK3.Cost13.Batch
