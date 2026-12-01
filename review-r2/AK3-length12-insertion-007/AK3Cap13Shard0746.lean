import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix746 : List Int := [-6,-6,-6,-1,-1,6]
private def w746_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,-6,-6,-1,-1,6]
private theorem k746_0 : ClosedSkeleton12 w746_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,-6,-6,-1,-1,6]
private theorem k746_1 : ClosedSkeleton12 w746_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_1 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w746_1 22 gates3 roots3) links3 = false
    have hp : readPairs w746_1 22 gates3 roots3 = [(code 6,code 7),(code 11,code 46),(code 53,code 46),(code 37,code 47),(code 29,code 2),(code 54,code 49),(code 28,code 1),(code 41,code 32),(code 47,code 32),(code 6,code 8),(code 49,code 52),(code 21,code 9),(code 37,code 40),(code 59,code 50),(code 8,code 50),(code 28,code 53),(code 9,code 10),(code 17,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w746_1 28 (by decide +kernel))
private def w746_2 : List Int := [1,1,1,-6,-1,-1,-6,-6,-6,-1,-1,6]
private theorem k746_2 : ClosedSkeleton12 w746_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_2 28 (by decide +kernel))
private def w746_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_3 : ClosedSkeleton12 w746_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_3 28 (by decide +kernel))
private def w746_4 : List Int := [6,6,6,-1,-6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_4 : ClosedSkeleton12 w746_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 28 (by decide +kernel))
private def w746_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_5 : ClosedSkeleton12 w746_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_5 28 (by decide +kernel))
private def w746_6 : List Int := [-6,-1,6,6,6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_6 : ClosedSkeleton12 w746_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_6 28 (by decide +kernel))
private def w746_7 : List Int := [6,-1,-1,-1,6,1,-6,-6,-6,-1,-1,6]
private theorem k746_7 : ClosedSkeleton12 w746_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_8 : List Int := [6,1,1,1,6,1,-6,-6,-6,-1,-1,6]
private theorem k746_8 : ClosedSkeleton12 w746_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_9 : List Int := [-6,-1,-1,6,-1,-6,-6,-6,-6,-1,-1,6]
private theorem k746_9 : ClosedSkeleton12 w746_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_10 : List Int := [-6,-1,-1,6,1,-6,-6,-6,-6,-1,-1,6]
private theorem k746_10 : ClosedSkeleton12 w746_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 28 (by decide +kernel))
private def w746_11 : List Int := [6,1,-6,-1,-6,-6,-6,-6,-6,-1,-1,6]
private theorem k746_11 : ClosedSkeleton12 w746_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 28 (by decide +kernel))
private def w746_12 : List Int := [6,6,1,-6,-6,-6,-6,-6,-6,-1,-1,6]
private theorem k746_12 : ClosedSkeleton12 w746_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 28 (by decide +kernel))
def bucket746 : List (List Int) := [w746_0,w746_1,w746_2,w746_3,w746_4,w746_5,w746_6,w746_7,w746_8,w746_9,w746_10,w746_11,w746_12]
private theorem cov746 : dfaShardWords suffix746 6 = bucket746 := by decide +kernel
theorem close746 (v : List Int) (hv : v ∈ dfaShardWords suffix746 6) : ClosedSkeleton12 v := by
  rw [cov746] at hv
  simp only [bucket746,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k746_0
  · exact hv.symm ▸ k746_1
  · exact hv.symm ▸ k746_2
  · exact hv.symm ▸ k746_3
  · exact hv.symm ▸ k746_4
  · exact hv.symm ▸ k746_5
  · exact hv.symm ▸ k746_6
  · exact hv.symm ▸ k746_7
  · exact hv.symm ▸ k746_8
  · exact hv.symm ▸ k746_9
  · exact hv.symm ▸ k746_10
  · exact hv.symm ▸ k746_11
  · exact hv.symm ▸ k746_12
#print axioms close746
end AK3.Cost13.Batch
