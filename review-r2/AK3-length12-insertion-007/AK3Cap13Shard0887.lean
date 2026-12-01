import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix887 : List Int := [6,1,6,6,1,6]
private def w887_0 : List Int := [-1,-6,-1,-1,-1,-1,6,1,6,6,1,6]
private theorem k887_0 : ClosedSkeleton12 w887_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_1 : List Int := [-1,-1,-1,-6,-1,-1,6,1,6,6,1,6]
private theorem k887_1 : ClosedSkeleton12 w887_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_2 : List Int := [1,1,1,-6,-1,-1,6,1,6,6,1,6]
private theorem k887_2 : ClosedSkeleton12 w887_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w887_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 28 (by decide +kernel))
private def w887_3 : List Int := [-6,-6,-6,-1,-6,-1,6,1,6,6,1,6]
private theorem k887_3 : ClosedSkeleton12 w887_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_4 : List Int := [6,6,6,-1,-6,-1,6,1,6,6,1,6]
private theorem k887_4 : ClosedSkeleton12 w887_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_5 : List Int := [-6,-1,-6,-6,-6,-1,6,1,6,6,1,6]
private theorem k887_5 : ClosedSkeleton12 w887_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w887_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_5 28 (by decide +kernel))
private def w887_6 : List Int := [-6,-1,6,6,6,-1,6,1,6,6,1,6]
private theorem k887_6 : ClosedSkeleton12 w887_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_7 : List Int := [6,-1,-1,-1,6,1,6,1,6,6,1,6]
private theorem k887_7 : ClosedSkeleton12 w887_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_8 : List Int := [6,1,1,1,6,1,6,1,6,6,1,6]
private theorem k887_8 : ClosedSkeleton12 w887_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_9 : List Int := [6,-1,-1,-6,-1,6,6,1,6,6,1,6]
private theorem k887_9 : ClosedSkeleton12 w887_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w887_9 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_9 28 (by decide +kernel))
private def w887_10 : List Int := [-6,1,6,-1,6,6,6,1,6,6,1,6]
private theorem k887_10 : ClosedSkeleton12 w887_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_11 : List Int := [-6,1,6,1,6,6,6,1,6,6,1,6]
private theorem k887_11 : ClosedSkeleton12 w887_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w887_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_11 28 (by decide +kernel))
private def w887_12 : List Int := [6,6,1,6,6,6,6,1,6,6,1,6]
private theorem k887_12 : ClosedSkeleton12 w887_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket887 : List (List Int) := [w887_0,w887_1,w887_2,w887_3,w887_4,w887_5,w887_6,w887_7,w887_8,w887_9,w887_10,w887_11,w887_12]
private theorem cov887 : dfaShardWords suffix887 6 = bucket887 := by decide +kernel
theorem close887 (v : List Int) (hv : v ∈ dfaShardWords suffix887 6) : ClosedSkeleton12 v := by
  rw [cov887] at hv
  simp only [bucket887,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k887_0
  · exact hv.symm ▸ k887_1
  · exact hv.symm ▸ k887_2
  · exact hv.symm ▸ k887_3
  · exact hv.symm ▸ k887_4
  · exact hv.symm ▸ k887_5
  · exact hv.symm ▸ k887_6
  · exact hv.symm ▸ k887_7
  · exact hv.symm ▸ k887_8
  · exact hv.symm ▸ k887_9
  · exact hv.symm ▸ k887_10
  · exact hv.symm ▸ k887_11
  · exact hv.symm ▸ k887_12
#print axioms close887
end AK3.Cost13.Batch
