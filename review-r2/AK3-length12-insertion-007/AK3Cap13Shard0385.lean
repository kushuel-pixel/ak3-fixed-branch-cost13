import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix385 : List Int := [1,6,-1,-6,-6,1]
private def w385_0 : List Int := [-1,-1,-6,-6,1,1,1,6,-1,-6,-6,1]
private theorem k385_0 : ClosedSkeleton12 w385_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_1 : List Int := [-6,1,-6,1,-6,1,1,6,-1,-6,-6,1]
private theorem k385_1 : ClosedSkeleton12 w385_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_2 : List Int := [-6,-6,1,-6,-6,1,1,6,-1,-6,-6,1]
private theorem k385_2 : ClosedSkeleton12 w385_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_3 : List Int := [6,-1,-6,-1,6,1,1,6,-1,-6,-6,1]
private theorem k385_3 : ClosedSkeleton12 w385_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w385_3 22 gates3 roots3) links3 = false
    have hp : readPairs w385_3 22 gates3 roots3 = [(code 47,code 25),(code 38,code 58),(code 5,code 14),(code 29,code 59),(code 32,code 50),(code 17,code 58),(code 8,code 36),(code 58,code 35),(code 51,code 55),(code 49,code 11),(code 50,code 46),(code 54,code 35),(code 53,code 31),(code 35,code 38),(code 22,code 33),(code 9,code 41),(code 46,code 32),(code 21,code 38)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_3 28 (by decide +kernel))
private def w385_4 : List Int := [6,-1,6,-1,6,1,1,6,-1,-6,-6,1]
private theorem k385_4 : ClosedSkeleton12 w385_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_5 : List Int := [-1,-6,-1,-6,-1,-6,1,6,-1,-6,-6,1]
private theorem k385_5 : ClosedSkeleton12 w385_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_6 : List Int := [-6,1,6,6,-1,-6,1,6,-1,-6,-6,1]
private theorem k385_6 : ClosedSkeleton12 w385_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_6 28 (by decide +kernel))
private def w385_7 : List Int := [1,6,1,6,1,-6,1,6,-1,-6,-6,1]
private theorem k385_7 : ClosedSkeleton12 w385_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_8 : List Int := [6,1,6,6,1,-6,1,6,-1,-6,-6,1]
private theorem k385_8 : ClosedSkeleton12 w385_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_9 : List Int := [-1,-6,-6,-1,-6,-6,1,6,-1,-6,-6,1]
private theorem k385_9 : ClosedSkeleton12 w385_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w385_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 28 (by decide +kernel))
private def w385_10 : List Int := [-6,-1,6,6,-1,6,1,6,-1,-6,-6,1]
private theorem k385_10 : ClosedSkeleton12 w385_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w385_10 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 28 (by decide +kernel))
private def w385_11 : List Int := [1,1,6,1,1,6,1,6,-1,-6,-6,1]
private theorem k385_11 : ClosedSkeleton12 w385_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_12 : List Int := [-1,6,1,-6,1,6,1,6,-1,-6,-6,1]
private theorem k385_12 : ClosedSkeleton12 w385_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_13 : List Int := [-1,6,1,6,1,6,1,6,-1,-6,-6,1]
private theorem k385_13 : ClosedSkeleton12 w385_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket385 : List (List Int) := [w385_0,w385_1,w385_2,w385_3,w385_4,w385_5,w385_6,w385_7,w385_8,w385_9,w385_10,w385_11,w385_12,w385_13]
private theorem cov385 : dfaShardWords suffix385 6 = bucket385 := by decide +kernel
theorem close385 (v : List Int) (hv : v ∈ dfaShardWords suffix385 6) : ClosedSkeleton12 v := by
  rw [cov385] at hv
  simp only [bucket385,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k385_0
  · exact hv.symm ▸ k385_1
  · exact hv.symm ▸ k385_2
  · exact hv.symm ▸ k385_3
  · exact hv.symm ▸ k385_4
  · exact hv.symm ▸ k385_5
  · exact hv.symm ▸ k385_6
  · exact hv.symm ▸ k385_7
  · exact hv.symm ▸ k385_8
  · exact hv.symm ▸ k385_9
  · exact hv.symm ▸ k385_10
  · exact hv.symm ▸ k385_11
  · exact hv.symm ▸ k385_12
  · exact hv.symm ▸ k385_13
#print axioms close385
end AK3.Cost13.Batch
