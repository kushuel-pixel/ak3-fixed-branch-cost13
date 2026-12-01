import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix667 : List Int := [-6,-1,6,-1,-6,-6]
private def w667_0 : List Int := [-1,-1,-6,-6,-1,-1,-6,-1,6,-1,-6,-6]
private theorem k667_0 : ClosedSkeleton12 w667_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_1 : List Int := [-6,1,-6,-1,-6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_1 : ClosedSkeleton12 w667_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_2 : List Int := [6,1,-6,1,-6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_2 : ClosedSkeleton12 w667_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_3 : List Int := [-6,-1,-6,-1,6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_3 : ClosedSkeleton12 w667_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_3 28 (by decide +kernel))
private def w667_4 : List Int := [-1,6,1,1,6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_4 : ClosedSkeleton12 w667_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_5 : List Int := [1,-6,-1,-1,-6,1,-6,-1,6,-1,-6,-6]
private theorem k667_5 : ClosedSkeleton12 w667_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_6 : List Int := [1,-6,1,1,-6,1,-6,-1,6,-1,-6,-6]
private theorem k667_6 : ClosedSkeleton12 w667_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_6 28 (by decide +kernel))
private def w667_7 : List Int := [-6,-1,6,-1,6,1,-6,-1,6,-1,-6,-6]
private theorem k667_7 : ClosedSkeleton12 w667_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w667_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_7 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w667_7 22 gates3 roots3) links3 = false
    have hp : readPairs w667_7 22 gates3 roots3 = [(code 51,code 47),(code 36,code 24),(code 59,code 30),(code 45,code 57),(code 10,code 11),(code 55,code 59),(code 22,code 8),(code 31,code 24),(code 11,code 13),(code 20,code 23),(code 2,code 41),(code 33,code 11),(code 5,code 53),(code 25,code 24),(code 41,code 43),(code 56,code 44),(code 52,code 59),(code 14,code 41)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_7 28 (by decide +kernel))
private def w667_8 : List Int := [1,6,6,6,6,1,-6,-1,6,-1,-6,-6]
private theorem k667_8 : ClosedSkeleton12 w667_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_9 : List Int := [-1,6,-1,-6,-1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_9 : ClosedSkeleton12 w667_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_10 : List Int := [1,6,-1,6,-1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_10 : ClosedSkeleton12 w667_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_11 : List Int := [-1,-6,-1,-6,1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_11 : ClosedSkeleton12 w667_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w667_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 28 (by decide +kernel))
private def w667_12 : List Int := [-6,1,6,6,1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_12 : ClosedSkeleton12 w667_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_13 : List Int := [-6,-6,-1,-1,-6,-6,-6,-1,6,-1,-6,-6]
private theorem k667_13 : ClosedSkeleton12 w667_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket667 : List (List Int) := [w667_0,w667_1,w667_2,w667_3,w667_4,w667_5,w667_6,w667_7,w667_8,w667_9,w667_10,w667_11,w667_12,w667_13]
private theorem cov667 : dfaShardWords suffix667 6 = bucket667 := by decide +kernel
theorem close667 (v : List Int) (hv : v ∈ dfaShardWords suffix667 6) : ClosedSkeleton12 v := by
  rw [cov667] at hv
  simp only [bucket667,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k667_0
  · exact hv.symm ▸ k667_1
  · exact hv.symm ▸ k667_2
  · exact hv.symm ▸ k667_3
  · exact hv.symm ▸ k667_4
  · exact hv.symm ▸ k667_5
  · exact hv.symm ▸ k667_6
  · exact hv.symm ▸ k667_7
  · exact hv.symm ▸ k667_8
  · exact hv.symm ▸ k667_9
  · exact hv.symm ▸ k667_10
  · exact hv.symm ▸ k667_11
  · exact hv.symm ▸ k667_12
  · exact hv.symm ▸ k667_13
#print axioms close667
end AK3.Cost13.Batch
