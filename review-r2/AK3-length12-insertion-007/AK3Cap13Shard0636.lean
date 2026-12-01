import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix636 : List Int := [-1,6,1,6,1,-6]
private def w636_0 : List Int := [1,6,-1,-1,-1,-1,-1,6,1,6,1,-6]
private theorem k636_0 : ClosedSkeleton12 w636_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_1 : List Int := [-6,-6,1,6,-1,-1,-1,6,1,6,1,-6]
private theorem k636_1 : ClosedSkeleton12 w636_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 28 (by decide +kernel))
private def w636_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,6,1,6,1,-6]
private theorem k636_2 : ClosedSkeleton12 w636_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_2 28 (by decide +kernel))
private def w636_3 : List Int := [-1,-1,-6,1,-6,-1,-1,6,1,6,1,-6]
private theorem k636_3 : ClosedSkeleton12 w636_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_4 : List Int := [-6,-6,-6,1,6,-1,-1,6,1,6,1,-6]
private theorem k636_4 : ClosedSkeleton12 w636_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_5 : List Int := [6,6,6,1,6,-1,-1,6,1,6,1,-6]
private theorem k636_5 : ClosedSkeleton12 w636_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_6 : List Int := [1,-6,-1,6,6,-1,-1,6,1,6,1,-6]
private theorem k636_6 : ClosedSkeleton12 w636_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_7 : List Int := [1,-6,1,6,6,-1,-1,6,1,6,1,-6]
private theorem k636_7 : ClosedSkeleton12 w636_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 28 (by decide +kernel))
private def w636_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,6,1,6,1,-6]
private theorem k636_8 : ClosedSkeleton12 w636_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_9 : List Int := [6,-1,-1,-6,1,-6,-1,6,1,6,1,-6]
private theorem k636_9 : ClosedSkeleton12 w636_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,6,1,6,1,-6]
private theorem k636_10 : ClosedSkeleton12 w636_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_11 : List Int := [-1,6,1,1,-6,-6,-1,6,1,6,1,-6]
private theorem k636_11 : ClosedSkeleton12 w636_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_12 : List Int := [-6,1,1,-6,-1,6,-1,6,1,6,1,-6]
private theorem k636_12 : ClosedSkeleton12 w636_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_12 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w636_12 22 gates3 roots3) links3 = false
    have hp : readPairs w636_12 22 gates3 roots3 = [(code 44,code 56),(code 16,code 46),(code 40,code 6),(code 19,code 32),(code 33,code 37),(code 18,code 53),(code 57,code 45),(code 42,code 32),(code 7,code 28),(code 4,code 50),(code 14,code 6),(code 16,code 47),(code 23,code 20),(code 18,code 50),(code 1,code 37),(code 39,code 46),(code 55,code 28),(code 42,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w636_12 28 (by decide +kernel))
private def w636_13 : List Int := [1,1,-6,-6,-1,6,-1,6,1,6,1,-6]
private theorem k636_13 : ClosedSkeleton12 w636_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_13 28 (by decide +kernel))
private def w636_14 : List Int := [-1,-6,-6,1,1,6,-1,6,1,6,1,-6]
private theorem k636_14 : ClosedSkeleton12 w636_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_15 : List Int := [-6,1,-6,-1,6,6,-1,6,1,6,1,-6]
private theorem k636_15 : ClosedSkeleton12 w636_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_16 : List Int := [6,1,-6,1,6,6,-1,6,1,6,1,-6]
private theorem k636_16 : ClosedSkeleton12 w636_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket636 : List (List Int) := [w636_0,w636_1,w636_2,w636_3,w636_4,w636_5,w636_6,w636_7,w636_8,w636_9,w636_10,w636_11,w636_12,w636_13,w636_14,w636_15,w636_16]
private theorem cov636 : dfaShardWords suffix636 6 = bucket636 := by decide +kernel
theorem close636 (v : List Int) (hv : v ∈ dfaShardWords suffix636 6) : ClosedSkeleton12 v := by
  rw [cov636] at hv
  simp only [bucket636,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k636_0
  · exact hv.symm ▸ k636_1
  · exact hv.symm ▸ k636_2
  · exact hv.symm ▸ k636_3
  · exact hv.symm ▸ k636_4
  · exact hv.symm ▸ k636_5
  · exact hv.symm ▸ k636_6
  · exact hv.symm ▸ k636_7
  · exact hv.symm ▸ k636_8
  · exact hv.symm ▸ k636_9
  · exact hv.symm ▸ k636_10
  · exact hv.symm ▸ k636_11
  · exact hv.symm ▸ k636_12
  · exact hv.symm ▸ k636_13
  · exact hv.symm ▸ k636_14
  · exact hv.symm ▸ k636_15
  · exact hv.symm ▸ k636_16
#print axioms close636
end AK3.Cost13.Batch
