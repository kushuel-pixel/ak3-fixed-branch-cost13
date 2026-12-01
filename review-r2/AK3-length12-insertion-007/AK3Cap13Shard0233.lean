import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix233 : List Int := [6,6,1,6,6,-1]
private def w233_0 : List Int := [6,-1,-6,-1,-1,-1,6,6,1,6,6,-1]
private theorem k233_0 : ClosedSkeleton12 w233_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_1 : List Int := [6,-1,6,-1,-1,-1,6,6,1,6,6,-1]
private theorem k233_1 : ClosedSkeleton12 w233_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_2 : List Int := [-6,-1,-1,-1,-6,-1,6,6,1,6,6,-1]
private theorem k233_2 : ClosedSkeleton12 w233_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_3 : List Int := [-6,1,1,1,-6,-1,6,6,1,6,6,-1]
private theorem k233_3 : ClosedSkeleton12 w233_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_4 : List Int := [1,1,-6,1,-6,-1,6,6,1,6,6,-1]
private theorem k233_4 : ClosedSkeleton12 w233_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_5 : List Int := [-1,-6,1,6,6,-1,6,6,1,6,6,-1]
private theorem k233_5 : ClosedSkeleton12 w233_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_5 28 (by decide +kernel))
private def w233_6 : List Int := [6,-1,-6,1,1,1,6,6,1,6,6,-1]
private theorem k233_6 : ClosedSkeleton12 w233_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_7 : List Int := [6,-1,6,1,1,1,6,6,1,6,6,-1]
private theorem k233_7 : ClosedSkeleton12 w233_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w233_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 28 (by decide +kernel))
private def w233_8 : List Int := [-1,-1,-1,6,1,1,6,6,1,6,6,-1]
private theorem k233_8 : ClosedSkeleton12 w233_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_8 28 (by decide +kernel))
private def w233_9 : List Int := [1,1,1,6,1,1,6,6,1,6,6,-1]
private theorem k233_9 : ClosedSkeleton12 w233_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_10 : List Int := [-1,-1,6,1,-6,1,6,6,1,6,6,-1]
private theorem k233_10 : ClosedSkeleton12 w233_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w233_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_10 28 (by decide +kernel))
private def w233_11 : List Int := [6,1,-6,-6,-6,1,6,6,1,6,6,-1]
private theorem k233_11 : ClosedSkeleton12 w233_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_12 : List Int := [1,6,1,6,6,1,6,6,1,6,6,-1]
private theorem k233_12 : ClosedSkeleton12 w233_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_13 : List Int := [6,1,6,6,6,1,6,6,1,6,6,-1]
private theorem k233_13 : ClosedSkeleton12 w233_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w233_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_13 28 (by decide +kernel))
private def w233_14 : List Int := [6,6,6,6,-1,6,6,6,1,6,6,-1]
private theorem k233_14 : ClosedSkeleton12 w233_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_15 : List Int := [-6,-6,-1,6,6,6,6,6,1,6,6,-1]
private theorem k233_15 : ClosedSkeleton12 w233_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_15 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w233_15 10 gates3 roots3) links3 = false
    have hp : readPairs w233_15 10 gates3 roots3 = [(code 25,code 30),(code 36,code 52),(code 22,code 8),(code 25,code 12),(code 52,code 2),(code 19,code 48),(code 36,code 13),(code 31,code 10),(code 5,code 53),(code 36,code 3),(code 10,code 52),(code 4,code 34),(code 31,code 43),(code 25,code 2),(code 51,code 47),(code 31,code 27),(code 2,code 10),(code 39,code 26)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w233_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_15 28 (by decide +kernel))
def bucket233 : List (List Int) := [w233_0,w233_1,w233_2,w233_3,w233_4,w233_5,w233_6,w233_7,w233_8,w233_9,w233_10,w233_11,w233_12,w233_13,w233_14,w233_15]
private theorem cov233 : dfaShardWords suffix233 6 = bucket233 := by decide +kernel
theorem close233 (v : List Int) (hv : v ∈ dfaShardWords suffix233 6) : ClosedSkeleton12 v := by
  rw [cov233] at hv
  simp only [bucket233,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k233_0
  · exact hv.symm ▸ k233_1
  · exact hv.symm ▸ k233_2
  · exact hv.symm ▸ k233_3
  · exact hv.symm ▸ k233_4
  · exact hv.symm ▸ k233_5
  · exact hv.symm ▸ k233_6
  · exact hv.symm ▸ k233_7
  · exact hv.symm ▸ k233_8
  · exact hv.symm ▸ k233_9
  · exact hv.symm ▸ k233_10
  · exact hv.symm ▸ k233_11
  · exact hv.symm ▸ k233_12
  · exact hv.symm ▸ k233_13
  · exact hv.symm ▸ k233_14
  · exact hv.symm ▸ k233_15
#print axioms close233
end AK3.Cost13.Batch
