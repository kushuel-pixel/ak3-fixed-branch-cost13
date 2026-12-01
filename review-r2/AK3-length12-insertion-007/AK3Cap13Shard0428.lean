import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix428 : List Int := [6,1,6,-1,6,1]
private def w428_0 : List Int := [-1,6,-1,-1,-1,-1,6,1,6,-1,6,1]
private theorem k428_0 : ClosedSkeleton12 w428_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_1 : List Int := [-6,-6,-6,-1,6,-1,6,1,6,-1,6,1]
private theorem k428_1 : ClosedSkeleton12 w428_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_2 : List Int := [6,6,6,-1,6,-1,6,1,6,-1,6,1]
private theorem k428_2 : ClosedSkeleton12 w428_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w428_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w428_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_2 28 (by decide +kernel))
private def w428_3 : List Int := [6,6,-1,-6,1,1,6,1,6,-1,6,1]
private theorem k428_3 : ClosedSkeleton12 w428_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 28 (by decide +kernel))
private def w428_4 : List Int := [1,1,6,1,-6,1,6,1,6,-1,6,1]
private theorem k428_4 : ClosedSkeleton12 w428_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_5 : List Int := [-1,6,1,-6,-6,1,6,1,6,-1,6,1]
private theorem k428_5 : ClosedSkeleton12 w428_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_6 : List Int := [1,1,6,1,6,1,6,1,6,-1,6,1]
private theorem k428_6 : ClosedSkeleton12 w428_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w428_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_6 28 (by decide +kernel))
private def w428_7 : List Int := [-1,6,1,6,6,1,6,1,6,-1,6,1]
private theorem k428_7 : ClosedSkeleton12 w428_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_8 : List Int := [-6,-1,-1,-6,-1,6,6,1,6,-1,6,1]
private theorem k428_8 : ClosedSkeleton12 w428_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_9 : List Int := [6,-1,-1,-6,1,6,6,1,6,-1,6,1]
private theorem k428_9 : ClosedSkeleton12 w428_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_10 : List Int := [1,6,1,1,6,6,6,1,6,-1,6,1]
private theorem k428_10 : ClosedSkeleton12 w428_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_11 : List Int := [6,1,6,1,6,6,6,1,6,-1,6,1]
private theorem k428_11 : ClosedSkeleton12 w428_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w428_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_11 28 (by decide +kernel))
def bucket428 : List (List Int) := [w428_0,w428_1,w428_2,w428_3,w428_4,w428_5,w428_6,w428_7,w428_8,w428_9,w428_10,w428_11]
private theorem cov428 : dfaShardWords suffix428 6 = bucket428 := by decide +kernel
theorem close428 (v : List Int) (hv : v ∈ dfaShardWords suffix428 6) : ClosedSkeleton12 v := by
  rw [cov428] at hv
  simp only [bucket428,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k428_0
  · exact hv.symm ▸ k428_1
  · exact hv.symm ▸ k428_2
  · exact hv.symm ▸ k428_3
  · exact hv.symm ▸ k428_4
  · exact hv.symm ▸ k428_5
  · exact hv.symm ▸ k428_6
  · exact hv.symm ▸ k428_7
  · exact hv.symm ▸ k428_8
  · exact hv.symm ▸ k428_9
  · exact hv.symm ▸ k428_10
  · exact hv.symm ▸ k428_11
#print axioms close428
end AK3.Cost13.Batch
