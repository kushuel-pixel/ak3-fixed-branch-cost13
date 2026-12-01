import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix581 : List Int := [6,1,-6,1,1,-6]
private def w581_0 : List Int := [1,-6,-1,6,-1,-1,6,1,-6,1,1,-6]
private theorem k581_0 : ClosedSkeleton12 w581_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_1 : List Int := [1,-6,1,6,-1,-1,6,1,-6,1,1,-6]
private theorem k581_1 : ClosedSkeleton12 w581_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_2 : List Int := [-1,6,6,1,6,-1,6,1,-6,1,1,-6]
private theorem k581_2 : ClosedSkeleton12 w581_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_3 : List Int := [-1,-6,1,6,1,1,6,1,-6,1,1,-6]
private theorem k581_3 : ClosedSkeleton12 w581_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_4 : List Int := [-1,-1,-6,-6,-6,1,6,1,-6,1,1,-6]
private theorem k581_4 : ClosedSkeleton12 w581_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w581_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_4 28 (by decide +kernel))
private def w581_5 : List Int := [1,6,6,-1,6,1,6,1,-6,1,1,-6]
private theorem k581_5 : ClosedSkeleton12 w581_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_6 : List Int := [1,6,6,1,6,1,6,1,-6,1,1,-6]
private theorem k581_6 : ClosedSkeleton12 w581_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_6 28 (by decide +kernel))
private def w581_7 : List Int := [-1,-1,6,6,6,1,6,1,-6,1,1,-6]
private theorem k581_7 : ClosedSkeleton12 w581_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_8 : List Int := [-1,-6,-1,-1,-1,6,6,1,-6,1,1,-6]
private theorem k581_8 : ClosedSkeleton12 w581_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w581_8 28 gates3 roots3) links3 (by decide +kernel)))
private def w581_9 : List Int := [-1,-1,-1,-6,-1,6,6,1,-6,1,1,-6]
private theorem k581_9 : ClosedSkeleton12 w581_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_9 28 (by decide +kernel))
private def w581_10 : List Int := [1,1,1,-6,-1,6,6,1,-6,1,1,-6]
private theorem k581_10 : ClosedSkeleton12 w581_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_11 : List Int := [-1,-6,1,1,1,6,6,1,-6,1,1,-6]
private theorem k581_11 : ClosedSkeleton12 w581_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_12 : List Int := [-6,-1,6,6,6,6,6,1,-6,1,1,-6]
private theorem k581_12 : ClosedSkeleton12 w581_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket581 : List (List Int) := [w581_0,w581_1,w581_2,w581_3,w581_4,w581_5,w581_6,w581_7,w581_8,w581_9,w581_10,w581_11,w581_12]
private theorem cov581 : dfaShardWords suffix581 6 = bucket581 := by decide +kernel
theorem close581 (v : List Int) (hv : v ∈ dfaShardWords suffix581 6) : ClosedSkeleton12 v := by
  rw [cov581] at hv
  simp only [bucket581,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k581_0
  · exact hv.symm ▸ k581_1
  · exact hv.symm ▸ k581_2
  · exact hv.symm ▸ k581_3
  · exact hv.symm ▸ k581_4
  · exact hv.symm ▸ k581_5
  · exact hv.symm ▸ k581_6
  · exact hv.symm ▸ k581_7
  · exact hv.symm ▸ k581_8
  · exact hv.symm ▸ k581_9
  · exact hv.symm ▸ k581_10
  · exact hv.symm ▸ k581_11
  · exact hv.symm ▸ k581_12
#print axioms close581
end AK3.Cost13.Batch
