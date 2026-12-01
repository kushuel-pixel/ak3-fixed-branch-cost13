import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix23 : List Int := [6,1,6,-1,-1,-1]
private def w23_0 : List Int := [6,-1,-6,-1,-6,-1,6,1,6,-1,-1,-1]
private theorem k23_0 : ClosedSkeleton12 w23_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_1 : List Int := [6,-1,6,-1,-6,-1,6,1,6,-1,-1,-1]
private theorem k23_1 : ClosedSkeleton12 w23_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w23_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_1 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w23_1 22 gates3 roots3) links3 = false
    have hp : readPairs w23_1 22 gates3 roots3 = [(code 3,code 58),(code 25,code 32),(code 8,code 8),(code 19,code 1),(code 21,code 2),(code 38,code 27),(code 27,code 35),(code 36,code 50),(code 53,code 53),(code 4,code 40),(code 17,code 52),(code 58,code 12),(code 12,code 38),(code 31,code 46),(code 47,code 47),(code 39,code 7),(code 54,code 10),(code 35,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_1 28 (by decide +kernel))
private def w23_2 : List Int := [1,6,-1,-1,6,-1,6,1,6,-1,-1,-1]
private theorem k23_2 : ClosedSkeleton12 w23_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w23_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_2 28 (by decide +kernel))
private def w23_3 : List Int := [-6,-6,1,6,6,-1,6,1,6,-1,-1,-1]
private theorem k23_3 : ClosedSkeleton12 w23_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_4 : List Int := [6,-1,-1,-6,1,1,6,1,6,-1,-1,-1]
private theorem k23_4 : ClosedSkeleton12 w23_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_5 : List Int := [-6,-1,-6,-1,-6,1,6,1,6,-1,-1,-1]
private theorem k23_5 : ClosedSkeleton12 w23_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_6 : List Int := [-1,6,1,1,-6,1,6,1,6,-1,-1,-1]
private theorem k23_6 : ClosedSkeleton12 w23_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_7 : List Int := [1,6,1,1,6,1,6,1,6,-1,-1,-1]
private theorem k23_7 : ClosedSkeleton12 w23_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_7 28 (by decide +kernel))
private def w23_8 : List Int := [6,1,6,1,6,1,6,1,6,-1,-1,-1]
private theorem k23_8 : ClosedSkeleton12 w23_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_9 : List Int := [-6,1,-6,-6,-1,6,6,1,6,-1,-1,-1]
private theorem k23_9 : ClosedSkeleton12 w23_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_10 : List Int := [-1,-6,-1,6,-1,6,6,1,6,-1,-1,-1]
private theorem k23_10 : ClosedSkeleton12 w23_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_11 : List Int := [-6,1,-6,-6,1,6,6,1,6,-1,-1,-1]
private theorem k23_11 : ClosedSkeleton12 w23_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_12 : List Int := [-1,-6,-1,6,1,6,6,1,6,-1,-1,-1]
private theorem k23_12 : ClosedSkeleton12 w23_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w23_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w23_12 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w23_12 28 gates3 roots3) links3 = false
    have hp : readPairs w23_12 28 gates3 roots3 = [(code 10,code 57),(code 45,code 14),(code 42,code 46),(code 16,code 35),(code 52,code 16),(code 31,code 38),(code 2,code 23),(code 20,code 55),(code 18,code 32),(code 42,code 38),(code 10,code 42),(code 25,code 58),(code 52,code 44),(code 56,code 33),(code 16,code 50),(code 18,code 58),(code 2,code 18),(code 36,code 35)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w23_13 : List Int := [6,6,-1,-1,6,6,6,1,6,-1,-1,-1]
private theorem k23_13 : ClosedSkeleton12 w23_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_14 : List Int := [-1,6,6,-1,6,6,6,1,6,-1,-1,-1]
private theorem k23_14 : ClosedSkeleton12 w23_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket23 : List (List Int) := [w23_0,w23_1,w23_2,w23_3,w23_4,w23_5,w23_6,w23_7,w23_8,w23_9,w23_10,w23_11,w23_12,w23_13,w23_14]
private theorem cov23 : dfaShardWords suffix23 6 = bucket23 := by decide +kernel
theorem close23 (v : List Int) (hv : v ∈ dfaShardWords suffix23 6) : ClosedSkeleton12 v := by
  rw [cov23] at hv
  simp only [bucket23,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k23_0
  · exact hv.symm ▸ k23_1
  · exact hv.symm ▸ k23_2
  · exact hv.symm ▸ k23_3
  · exact hv.symm ▸ k23_4
  · exact hv.symm ▸ k23_5
  · exact hv.symm ▸ k23_6
  · exact hv.symm ▸ k23_7
  · exact hv.symm ▸ k23_8
  · exact hv.symm ▸ k23_9
  · exact hv.symm ▸ k23_10
  · exact hv.symm ▸ k23_11
  · exact hv.symm ▸ k23_12
  · exact hv.symm ▸ k23_13
  · exact hv.symm ▸ k23_14
#print axioms close23
end AK3.Cost13.Batch
