import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix462 : List Int := [-1,-6,-1,6,6,1]
private def w462_0 : List Int := [6,-1,-1,-6,-1,-1,-1,-6,-1,6,6,1]
private theorem k462_0 : ClosedSkeleton12 w462_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_1 : List Int := [-1,-6,1,1,-6,-1,-1,-6,-1,6,6,1]
private theorem k462_1 : ClosedSkeleton12 w462_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_2 : List Int := [-6,1,6,-1,6,-1,-1,-6,-1,6,6,1]
private theorem k462_2 : ClosedSkeleton12 w462_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_3 : List Int := [-6,1,6,1,6,-1,-1,-6,-1,6,6,1]
private theorem k462_3 : ClosedSkeleton12 w462_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_4 : List Int := [6,6,1,6,6,-1,-1,-6,-1,6,6,1]
private theorem k462_4 : ClosedSkeleton12 w462_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_5 : List Int := [-6,-1,6,6,-1,-6,-1,-6,-1,6,6,1]
private theorem k462_5 : ClosedSkeleton12 w462_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_6 : List Int := [1,1,6,1,1,-6,-1,-6,-1,6,6,1]
private theorem k462_6 : ClosedSkeleton12 w462_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_7 : List Int := [-1,6,1,-6,1,-6,-1,-6,-1,6,6,1]
private theorem k462_7 : ClosedSkeleton12 w462_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_8 : List Int := [-1,6,1,6,1,-6,-1,-6,-1,6,6,1]
private theorem k462_8 : ClosedSkeleton12 w462_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w462_8 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_8 28 (by decide +kernel))
private def w462_9 : List Int := [1,-6,-6,-1,-6,-6,-1,-6,-1,6,6,1]
private theorem k462_9 : ClosedSkeleton12 w462_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_10 : List Int := [1,-6,-1,-6,-1,6,-1,-6,-1,6,6,1]
private theorem k462_10 : ClosedSkeleton12 w462_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_11 : List Int := [1,-6,1,-6,-1,6,-1,-6,-1,6,6,1]
private theorem k462_11 : ClosedSkeleton12 w462_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_12 : List Int := [-1,-1,6,1,1,6,-1,-6,-1,6,6,1]
private theorem k462_12 : ClosedSkeleton12 w462_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_13 : List Int := [6,1,-6,-6,1,6,-1,-6,-1,6,6,1]
private theorem k462_13 : ClosedSkeleton12 w462_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_14 : List Int := [-1,-6,-6,-1,6,6,-1,-6,-1,6,6,1]
private theorem k462_14 : ClosedSkeleton12 w462_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_14 28 (by decide +kernel))
def bucket462 : List (List Int) := [w462_0,w462_1,w462_2,w462_3,w462_4,w462_5,w462_6,w462_7,w462_8,w462_9,w462_10,w462_11,w462_12,w462_13,w462_14]
private theorem cov462 : dfaShardWords suffix462 6 = bucket462 := by decide +kernel
theorem close462 (v : List Int) (hv : v ∈ dfaShardWords suffix462 6) : ClosedSkeleton12 v := by
  rw [cov462] at hv
  simp only [bucket462,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k462_0
  · exact hv.symm ▸ k462_1
  · exact hv.symm ▸ k462_2
  · exact hv.symm ▸ k462_3
  · exact hv.symm ▸ k462_4
  · exact hv.symm ▸ k462_5
  · exact hv.symm ▸ k462_6
  · exact hv.symm ▸ k462_7
  · exact hv.symm ▸ k462_8
  · exact hv.symm ▸ k462_9
  · exact hv.symm ▸ k462_10
  · exact hv.symm ▸ k462_11
  · exact hv.symm ▸ k462_12
  · exact hv.symm ▸ k462_13
  · exact hv.symm ▸ k462_14
#print axioms close462
end AK3.Cost13.Batch
