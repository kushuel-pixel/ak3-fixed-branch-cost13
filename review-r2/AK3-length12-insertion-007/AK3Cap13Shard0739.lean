import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix739 : List Int := [-6,-1,-6,-1,-1,6]
private def w739_0 : List Int := [-1,6,-1,-6,-1,-1,-6,-1,-6,-1,-1,6]
private theorem k739_0 : ClosedSkeleton12 w739_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w739_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_0 28 (by decide +kernel))
private def w739_1 : List Int := [1,6,-1,6,-1,-1,-6,-1,-6,-1,-1,6]
private theorem k739_1 : ClosedSkeleton12 w739_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_2 : List Int := [-6,-6,-1,-1,-6,-1,-6,-1,-6,-1,-1,6]
private theorem k739_2 : ClosedSkeleton12 w739_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_3 : List Int := [1,-6,-6,1,6,-1,-6,-1,-6,-1,-1,6]
private theorem k739_3 : ClosedSkeleton12 w739_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_4 : List Int := [6,-1,-1,6,6,-1,-6,-1,-6,-1,-1,6]
private theorem k739_4 : ClosedSkeleton12 w739_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_5 : List Int := [1,6,1,6,1,1,-6,-1,-6,-1,-1,6]
private theorem k739_5 : ClosedSkeleton12 w739_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 28 (by decide +kernel))
private def w739_6 : List Int := [6,1,6,6,1,1,-6,-1,-6,-1,-1,6]
private theorem k739_6 : ClosedSkeleton12 w739_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_7 : List Int := [-1,-6,-6,-1,-6,1,-6,-1,-6,-1,-1,6]
private theorem k739_7 : ClosedSkeleton12 w739_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_8 : List Int := [1,-6,-6,-1,6,1,-6,-1,-6,-1,-1,6]
private theorem k739_8 : ClosedSkeleton12 w739_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_9 : List Int := [-1,-1,-1,-6,1,-6,-6,-1,-6,-1,-1,6]
private theorem k739_9 : ClosedSkeleton12 w739_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_10 : List Int := [1,1,1,-6,1,-6,-6,-1,-6,-1,-1,6]
private theorem k739_10 : ClosedSkeleton12 w739_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w739_10 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 28 (by decide +kernel))
private def w739_11 : List Int := [-6,1,-6,-6,-6,-6,-6,-1,-6,-1,-1,6]
private theorem k739_11 : ClosedSkeleton12 w739_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket739 : List (List Int) := [w739_0,w739_1,w739_2,w739_3,w739_4,w739_5,w739_6,w739_7,w739_8,w739_9,w739_10,w739_11]
private theorem cov739 : dfaShardWords suffix739 6 = bucket739 := by decide +kernel
theorem close739 (v : List Int) (hv : v ∈ dfaShardWords suffix739 6) : ClosedSkeleton12 v := by
  rw [cov739] at hv
  simp only [bucket739,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k739_0
  · exact hv.symm ▸ k739_1
  · exact hv.symm ▸ k739_2
  · exact hv.symm ▸ k739_3
  · exact hv.symm ▸ k739_4
  · exact hv.symm ▸ k739_5
  · exact hv.symm ▸ k739_6
  · exact hv.symm ▸ k739_7
  · exact hv.symm ▸ k739_8
  · exact hv.symm ▸ k739_9
  · exact hv.symm ▸ k739_10
  · exact hv.symm ▸ k739_11
#print axioms close739
end AK3.Cost13.Batch
