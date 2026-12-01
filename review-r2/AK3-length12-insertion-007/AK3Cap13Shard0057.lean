import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix57 : List Int := [-1,-6,-1,6,-1,-1]
private def w57_0 : List Int := [1,-6,-1,6,-1,-1,-1,-6,-1,6,-1,-1]
private theorem k57_0 : ClosedSkeleton12 w57_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_1 : List Int := [1,-6,1,6,-1,-1,-1,-6,-1,6,-1,-1]
private theorem k57_1 : ClosedSkeleton12 w57_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_1 28 (by decide +kernel))
private def w57_2 : List Int := [-1,6,6,1,6,-1,-1,-6,-1,6,-1,-1]
private theorem k57_2 : ClosedSkeleton12 w57_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w57_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w57_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_2 28 (by decide +kernel))
private def w57_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-6,-1,6,-1,-1]
private theorem k57_3 : ClosedSkeleton12 w57_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_4 : List Int := [-1,6,1,1,1,-6,-1,-6,-1,6,-1,-1]
private theorem k57_4 : ClosedSkeleton12 w57_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-6,-1,6,-1,-1]
private theorem k57_5 : ClosedSkeleton12 w57_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-6,-1,6,-1,-1]
private theorem k57_6 : ClosedSkeleton12 w57_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_7 : List Int := [1,1,1,-6,-1,6,-1,-6,-1,6,-1,-1]
private theorem k57_7 : ClosedSkeleton12 w57_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_7 28 (by decide +kernel))
private def w57_8 : List Int := [-1,-6,1,1,1,6,-1,-6,-1,6,-1,-1]
private theorem k57_8 : ClosedSkeleton12 w57_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w57_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_8 28 (by decide +kernel))
private def w57_9 : List Int := [-6,-1,6,6,6,6,-1,-6,-1,6,-1,-1]
private theorem k57_9 : ClosedSkeleton12 w57_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket57 : List (List Int) := [w57_0,w57_1,w57_2,w57_3,w57_4,w57_5,w57_6,w57_7,w57_8,w57_9]
private theorem cov57 : dfaShardWords suffix57 6 = bucket57 := by decide +kernel
theorem close57 (v : List Int) (hv : v ∈ dfaShardWords suffix57 6) : ClosedSkeleton12 v := by
  rw [cov57] at hv
  simp only [bucket57,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k57_0
  · exact hv.symm ▸ k57_1
  · exact hv.symm ▸ k57_2
  · exact hv.symm ▸ k57_3
  · exact hv.symm ▸ k57_4
  · exact hv.symm ▸ k57_5
  · exact hv.symm ▸ k57_6
  · exact hv.symm ▸ k57_7
  · exact hv.symm ▸ k57_8
  · exact hv.symm ▸ k57_9
#print axioms close57
end AK3.Cost13.Batch
