import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix599 : List Int := [-6,-6,-1,-6,1,-6]
private def w599_0 : List Int := [-1,-6,1,6,-1,-1,-6,-6,-1,-6,1,-6]
private theorem k599_0 : ClosedSkeleton12 w599_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_1 : List Int := [-6,1,1,-6,-6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_1 : ClosedSkeleton12 w599_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_2 : List Int := [1,1,-6,-6,-6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_2 : ClosedSkeleton12 w599_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_3 : List Int := [6,6,1,1,6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_3 : ClosedSkeleton12 w599_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_4 : List Int := [1,1,6,6,6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_4 : ClosedSkeleton12 w599_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w599_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_4 28 (by decide +kernel))
private def w599_5 : List Int := [-6,-1,-6,-6,1,1,-6,-6,-1,-6,1,-6]
private theorem k599_5 : ClosedSkeleton12 w599_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w599_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w599_5 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w599_5 28 (by decide +kernel))
private def w599_6 : List Int := [-1,6,6,1,6,1,-6,-6,-1,-6,1,-6]
private theorem k599_6 : ClosedSkeleton12 w599_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_7 : List Int := [1,6,-1,-1,-1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_7 : ClosedSkeleton12 w599_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_7 28 (by decide +kernel))
private def w599_8 : List Int := [-6,-6,1,6,-1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_8 : ClosedSkeleton12 w599_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_9 : List Int := [1,6,1,1,1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_9 : ClosedSkeleton12 w599_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_10 : List Int := [6,1,6,1,1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_10 : ClosedSkeleton12 w599_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w599_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_10 28 (by decide +kernel))
private def w599_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,-6,-1,-6,1,-6]
private theorem k599_11 : ClosedSkeleton12 w599_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_12 : List Int := [-1,-1,-6,1,-6,-6,-6,-6,-1,-6,1,-6]
private theorem k599_12 : ClosedSkeleton12 w599_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket599 : List (List Int) := [w599_0,w599_1,w599_2,w599_3,w599_4,w599_5,w599_6,w599_7,w599_8,w599_9,w599_10,w599_11,w599_12]
private theorem cov599 : dfaShardWords suffix599 6 = bucket599 := by decide +kernel
theorem close599 (v : List Int) (hv : v ∈ dfaShardWords suffix599 6) : ClosedSkeleton12 v := by
  rw [cov599] at hv
  simp only [bucket599,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k599_0
  · exact hv.symm ▸ k599_1
  · exact hv.symm ▸ k599_2
  · exact hv.symm ▸ k599_3
  · exact hv.symm ▸ k599_4
  · exact hv.symm ▸ k599_5
  · exact hv.symm ▸ k599_6
  · exact hv.symm ▸ k599_7
  · exact hv.symm ▸ k599_8
  · exact hv.symm ▸ k599_9
  · exact hv.symm ▸ k599_10
  · exact hv.symm ▸ k599_11
  · exact hv.symm ▸ k599_12
#print axioms close599
end AK3.Cost13.Batch
