import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix856 : List Int := [-6,-1,-6,-6,1,6]
private def w856_0 : List Int := [-1,-1,-1,6,-1,-1,-6,-1,-6,-6,1,6]
private theorem k856_0 : ClosedSkeleton12 w856_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w856_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w856_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_0 28 (by decide +kernel))
private def w856_1 : List Int := [1,1,1,6,-1,-1,-6,-1,-6,-6,1,6]
private theorem k856_1 : ClosedSkeleton12 w856_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_2 : List Int := [6,-1,-6,-6,-6,-1,-6,-1,-6,-6,1,6]
private theorem k856_2 : ClosedSkeleton12 w856_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_3 : List Int := [6,-1,6,6,6,-1,-6,-1,-6,-6,1,6]
private theorem k856_3 : ClosedSkeleton12 w856_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_4 : List Int := [-6,-6,-1,-6,1,1,-6,-1,-6,-6,1,6]
private theorem k856_4 : ClosedSkeleton12 w856_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_5 : List Int := [-6,-6,-1,6,1,1,-6,-1,-6,-6,1,6]
private theorem k856_5 : ClosedSkeleton12 w856_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_6 : List Int := [-6,-1,-1,-1,-6,1,-6,-1,-6,-6,1,6]
private theorem k856_6 : ClosedSkeleton12 w856_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_7 : List Int := [-6,1,1,1,-6,1,-6,-1,-6,-6,1,6]
private theorem k856_7 : ClosedSkeleton12 w856_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_8 : List Int := [1,1,-6,1,-6,1,-6,-1,-6,-6,1,6]
private theorem k856_8 : ClosedSkeleton12 w856_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_9 : List Int := [-1,-6,1,6,6,1,-6,-1,-6,-6,1,6]
private theorem k856_9 : ClosedSkeleton12 w856_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_10 : List Int := [1,-6,-6,-1,-1,-6,-6,-1,-6,-6,1,6]
private theorem k856_10 : ClosedSkeleton12 w856_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w856_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_10 28 (by decide +kernel))
private def w856_11 : List Int := [-1,-1,-6,-6,1,-6,-6,-1,-6,-6,1,6]
private theorem k856_11 : ClosedSkeleton12 w856_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w856_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_11 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w856_11 16 gates3 roots3) links3 = false
    have hp : readPairs w856_11 16 gates3 roots3 = [(code 44,code 17),(code 30,code 0),(code 53,code 27),(code 21,code 34),(code 39,code 47),(code 7,code 10),(code 57,code 54),(code 13,code 0),(code 47,code 12),(code 17,code 26),(code 19,code 8),(code 1,code 2),(code 23,code 21),(code 43,code 0),(code 8,code 3),(code 54,code 48),(code 4,code 53),(code 40,code 52)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_11 28 (by decide +kernel))
private def w856_12 : List Int := [-6,1,-6,1,-6,-6,-6,-1,-6,-6,1,6]
private theorem k856_12 : ClosedSkeleton12 w856_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_13 : List Int := [-6,-6,1,-6,-6,-6,-6,-1,-6,-6,1,6]
private theorem k856_13 : ClosedSkeleton12 w856_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket856 : List (List Int) := [w856_0,w856_1,w856_2,w856_3,w856_4,w856_5,w856_6,w856_7,w856_8,w856_9,w856_10,w856_11,w856_12,w856_13]
private theorem cov856 : dfaShardWords suffix856 6 = bucket856 := by decide +kernel
theorem close856 (v : List Int) (hv : v ∈ dfaShardWords suffix856 6) : ClosedSkeleton12 v := by
  rw [cov856] at hv
  simp only [bucket856,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k856_0
  · exact hv.symm ▸ k856_1
  · exact hv.symm ▸ k856_2
  · exact hv.symm ▸ k856_3
  · exact hv.symm ▸ k856_4
  · exact hv.symm ▸ k856_5
  · exact hv.symm ▸ k856_6
  · exact hv.symm ▸ k856_7
  · exact hv.symm ▸ k856_8
  · exact hv.symm ▸ k856_9
  · exact hv.symm ▸ k856_10
  · exact hv.symm ▸ k856_11
  · exact hv.symm ▸ k856_12
  · exact hv.symm ▸ k856_13
#print axioms close856
end AK3.Cost13.Batch
