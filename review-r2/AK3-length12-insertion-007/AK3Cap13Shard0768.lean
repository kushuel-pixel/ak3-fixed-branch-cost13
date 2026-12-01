import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix768 : List Int := [-1,-6,1,-6,-1,6]
private def w768_0 : List Int := [6,6,-1,-6,-1,-1,-1,-6,1,-6,-1,6]
private theorem k768_0 : ClosedSkeleton12 w768_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_1 : List Int := [-1,-1,6,-1,-6,-1,-1,-6,1,-6,-1,6]
private theorem k768_1 : ClosedSkeleton12 w768_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_2 : List Int := [1,6,-1,6,6,-1,-1,-6,1,-6,-1,6]
private theorem k768_2 : ClosedSkeleton12 w768_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,-6,1,-6,-1,6]
private theorem k768_3 : ClosedSkeleton12 w768_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_4 : List Int := [-6,1,1,-6,1,-6,-1,-6,1,-6,-1,6]
private theorem k768_4 : ClosedSkeleton12 w768_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_5 : List Int := [1,1,-6,-6,1,-6,-1,-6,1,-6,-1,6]
private theorem k768_5 : ClosedSkeleton12 w768_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w768_5 4 gates3 roots3) links3 = false
    have hp : readPairs w768_5 4 gates3 roots3 = [(code 39,code 31),(code 57,code 42),(code 59,code 9),(code 8,code 52),(code 2,code 33),(code 21,code 27),(code 19,code 25),(code 23,code 18),(code 11,code 29),(code 53,code 10),(code 52,code 14),(code 17,code 12),(code 4,code 36),(code 44,code 16),(code 41,code 49),(code 47,code 2),(code 10,code 55),(code 54,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w768_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w768_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w768_6 : List Int := [-1,6,-1,-1,-6,-6,-1,-6,1,-6,-1,6]
private theorem k768_6 : ClosedSkeleton12 w768_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w768_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w768_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w768_6 28 (by decide +kernel))
private def w768_7 : List Int := [-6,-1,-6,1,-6,-6,-1,-6,1,-6,-1,6]
private theorem k768_7 : ClosedSkeleton12 w768_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_8 : List Int := [-1,-6,-6,-1,-1,6,-1,-6,1,-6,-1,6]
private theorem k768_8 : ClosedSkeleton12 w768_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_9 : List Int := [-6,1,1,-6,1,6,-1,-6,1,-6,-1,6]
private theorem k768_9 : ClosedSkeleton12 w768_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_10 : List Int := [1,1,-6,-6,1,6,-1,-6,1,-6,-1,6]
private theorem k768_10 : ClosedSkeleton12 w768_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_11 : List Int := [-1,6,-1,-1,6,6,-1,-6,1,-6,-1,6]
private theorem k768_11 : ClosedSkeleton12 w768_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_12 : List Int := [-6,-1,-6,1,6,6,-1,-6,1,-6,-1,6]
private theorem k768_12 : ClosedSkeleton12 w768_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket768 : List (List Int) := [w768_0,w768_1,w768_2,w768_3,w768_4,w768_5,w768_6,w768_7,w768_8,w768_9,w768_10,w768_11,w768_12]
private theorem cov768 : dfaShardWords suffix768 6 = bucket768 := by decide +kernel
theorem close768 (v : List Int) (hv : v ∈ dfaShardWords suffix768 6) : ClosedSkeleton12 v := by
  rw [cov768] at hv
  simp only [bucket768,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k768_0
  · exact hv.symm ▸ k768_1
  · exact hv.symm ▸ k768_2
  · exact hv.symm ▸ k768_3
  · exact hv.symm ▸ k768_4
  · exact hv.symm ▸ k768_5
  · exact hv.symm ▸ k768_6
  · exact hv.symm ▸ k768_7
  · exact hv.symm ▸ k768_8
  · exact hv.symm ▸ k768_9
  · exact hv.symm ▸ k768_10
  · exact hv.symm ▸ k768_11
  · exact hv.symm ▸ k768_12
#print axioms close768
end AK3.Cost13.Batch
