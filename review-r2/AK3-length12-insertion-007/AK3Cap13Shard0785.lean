import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix785 : List Int := [6,-1,-1,6,-1,6]
private def w785_0 : List Int := [-6,-6,-1,-1,-1,-1,6,-1,-1,6,-1,6]
private theorem k785_0 : ClosedSkeleton12 w785_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_1 : List Int := [-1,-6,-1,-1,-6,-1,6,-1,-1,6,-1,6]
private theorem k785_1 : ClosedSkeleton12 w785_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_1 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w785_1 22 gates3 roots3) links3 = false
    have hp : readPairs w785_1 22 gates3 roots3 = [(code 54,code 19),(code 7,code 52),(code 59,code 14),(code 33,code 3),(code 52,code 37),(code 32,code 12),(code 21,code 4),(code 1,code 10),(code 11,code 55),(code 14,code 27),(code 10,code 6),(code 50,code 3),(code 17,code 39),(code 40,code 2),(code 41,code 33),(code 55,code 12),(code 2,code 28),(code 46,code 27)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w785_1 28 (by decide +kernel))
private def w785_2 : List Int := [-1,-1,-1,-6,-6,-1,6,-1,-1,6,-1,6]
private theorem k785_2 : ClosedSkeleton12 w785_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_3 : List Int := [1,1,1,-6,-6,-1,6,-1,-1,6,-1,6]
private theorem k785_3 : ClosedSkeleton12 w785_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_4 : List Int := [-6,-1,6,1,6,-1,6,-1,-1,6,-1,6]
private theorem k785_4 : ClosedSkeleton12 w785_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_5 : List Int := [6,6,6,6,1,1,6,-1,-1,6,-1,6]
private theorem k785_5 : ClosedSkeleton12 w785_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_6 : List Int := [1,6,-1,-1,-6,1,6,-1,-1,6,-1,6]
private theorem k785_6 : ClosedSkeleton12 w785_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_7 : List Int := [-6,1,-6,1,6,1,6,-1,-1,6,-1,6]
private theorem k785_7 : ClosedSkeleton12 w785_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w785_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_7 28 (by decide +kernel))
private def w785_8 : List Int := [6,-1,-1,-1,-1,6,6,-1,-1,6,-1,6]
private theorem k785_8 : ClosedSkeleton12 w785_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w785_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w785_8 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_8 28 (by decide +kernel))
private def w785_9 : List Int := [-1,-6,1,-6,-1,6,6,-1,-1,6,-1,6]
private theorem k785_9 : ClosedSkeleton12 w785_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_10 : List Int := [1,6,1,-6,1,6,6,-1,-1,6,-1,6]
private theorem k785_10 : ClosedSkeleton12 w785_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_11 : List Int := [-6,-6,1,1,6,6,6,-1,-1,6,-1,6]
private theorem k785_11 : ClosedSkeleton12 w785_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_12 : List Int := [6,1,1,6,6,6,6,-1,-1,6,-1,6]
private theorem k785_12 : ClosedSkeleton12 w785_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket785 : List (List Int) := [w785_0,w785_1,w785_2,w785_3,w785_4,w785_5,w785_6,w785_7,w785_8,w785_9,w785_10,w785_11,w785_12]
private theorem cov785 : dfaShardWords suffix785 6 = bucket785 := by decide +kernel
theorem close785 (v : List Int) (hv : v ∈ dfaShardWords suffix785 6) : ClosedSkeleton12 v := by
  rw [cov785] at hv
  simp only [bucket785,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k785_0
  · exact hv.symm ▸ k785_1
  · exact hv.symm ▸ k785_2
  · exact hv.symm ▸ k785_3
  · exact hv.symm ▸ k785_4
  · exact hv.symm ▸ k785_5
  · exact hv.symm ▸ k785_6
  · exact hv.symm ▸ k785_7
  · exact hv.symm ▸ k785_8
  · exact hv.symm ▸ k785_9
  · exact hv.symm ▸ k785_10
  · exact hv.symm ▸ k785_11
  · exact hv.symm ▸ k785_12
#print axioms close785
end AK3.Cost13.Batch
