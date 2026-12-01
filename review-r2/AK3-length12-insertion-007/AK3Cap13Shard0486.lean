import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix486 : List Int := [-1,-1,-1,-1,-1,-6]
private def w486_0 : List Int := [6,6,-1,6,6,-1,-1,-1,-1,-1,-1,-6]
private theorem k486_0 : ClosedSkeleton12 w486_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w486_0 4 gates3 roots3) links3 = false
    have hp : readPairs w486_0 4 gates3 roots3 = [(code 6,code 17),(code 33,code 34),(code 27,code 26),(code 7,code 20),(code 57,code 58),(code 16,code 53),(code 28,code 54),(code 14,code 26),(code 12,code 48),(code 1,code 56),(code 23,code 35),(code 42,code 47),(code 37,code 21),(code 55,code 48),(code 3,code 34),(code 40,code 45),(code 44,code 38),(code 18,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_0 28 (by decide +kernel))
private def w486_1 : List Int := [-1,6,6,6,6,-1,-1,-1,-1,-1,-1,-6]
private theorem k486_1 : ClosedSkeleton12 w486_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_2 : ClosedSkeleton12 w486_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_3 : List Int := [1,-6,1,-6,-1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_3 : ClosedSkeleton12 w486_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_4 : List Int := [-1,-1,6,1,1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_4 : ClosedSkeleton12 w486_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w486_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w486_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_4 28 (by decide +kernel))
private def w486_5 : List Int := [6,1,-6,-6,1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_5 : ClosedSkeleton12 w486_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_6 : ClosedSkeleton12 w486_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_7 : List Int := [-6,1,6,6,-1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_7 : ClosedSkeleton12 w486_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_7 28 (by decide +kernel))
private def w486_8 : List Int := [1,6,1,6,1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_8 : ClosedSkeleton12 w486_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_8 28 (by decide +kernel))
private def w486_9 : List Int := [6,1,6,6,1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_9 : ClosedSkeleton12 w486_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_10 : List Int := [1,-6,-6,-1,6,6,-1,-1,-1,-1,-1,-6]
private theorem k486_10 : ClosedSkeleton12 w486_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 28 (by decide +kernel))
def bucket486 : List (List Int) := [w486_0,w486_1,w486_2,w486_3,w486_4,w486_5,w486_6,w486_7,w486_8,w486_9,w486_10]
private theorem cov486 : dfaShardWords suffix486 6 = bucket486 := by decide +kernel
theorem close486 (v : List Int) (hv : v ∈ dfaShardWords suffix486 6) : ClosedSkeleton12 v := by
  rw [cov486] at hv
  simp only [bucket486,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k486_0
  · exact hv.symm ▸ k486_1
  · exact hv.symm ▸ k486_2
  · exact hv.symm ▸ k486_3
  · exact hv.symm ▸ k486_4
  · exact hv.symm ▸ k486_5
  · exact hv.symm ▸ k486_6
  · exact hv.symm ▸ k486_7
  · exact hv.symm ▸ k486_8
  · exact hv.symm ▸ k486_9
  · exact hv.symm ▸ k486_10
#print axioms close486
end AK3.Cost13.Batch
