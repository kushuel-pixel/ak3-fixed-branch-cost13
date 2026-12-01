import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix777 : List Int := [1,1,-6,-6,-1,6]
private def w777_0 : List Int := [-6,-6,1,1,1,1,1,1,-6,-6,-1,6]
private theorem k777_0 : ClosedSkeleton12 w777_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_1 : List Int := [6,1,1,-6,1,1,1,1,-6,-6,-1,6]
private theorem k777_1 : ClosedSkeleton12 w777_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_2 : List Int := [6,1,1,6,1,1,1,1,-6,-6,-1,6]
private theorem k777_2 : ClosedSkeleton12 w777_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_3 : List Int := [-1,-6,-1,-1,-6,1,1,1,-6,-6,-1,6]
private theorem k777_3 : ClosedSkeleton12 w777_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w777_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_3 28 (by decide +kernel))
private def w777_4 : List Int := [-1,-1,-1,-6,-6,1,1,1,-6,-6,-1,6]
private theorem k777_4 : ClosedSkeleton12 w777_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_4 28 (by decide +kernel))
private def w777_5 : List Int := [1,1,1,-6,-6,1,1,1,-6,-6,-1,6]
private theorem k777_5 : ClosedSkeleton12 w777_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_5 28 (by decide +kernel))
private def w777_6 : List Int := [-6,-1,6,1,6,1,1,1,-6,-6,-1,6]
private theorem k777_6 : ClosedSkeleton12 w777_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_7 : List Int := [-1,-1,6,-1,-1,-6,1,1,-6,-6,-1,6]
private theorem k777_7 : ClosedSkeleton12 w777_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_8 : List Int := [-1,6,-1,6,-1,-6,1,1,-6,-6,-1,6]
private theorem k777_8 : ClosedSkeleton12 w777_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_9 : List Int := [1,-6,-1,-6,1,-6,1,1,-6,-6,-1,6]
private theorem k777_9 : ClosedSkeleton12 w777_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_10 : List Int := [1,-6,1,-6,1,-6,1,1,-6,-6,-1,6]
private theorem k777_10 : ClosedSkeleton12 w777_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_11 : List Int := [6,-1,-1,-6,-6,-6,1,1,-6,-6,-1,6]
private theorem k777_11 : ClosedSkeleton12 w777_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_12 : List Int := [-1,6,-1,-6,-1,6,1,1,-6,-6,-1,6]
private theorem k777_12 : ClosedSkeleton12 w777_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w777_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_12 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w777_12 16 gates3 roots3) links3 = false
    have hp : readPairs w777_12 16 gates3 roots3 = [(code 21,code 26),(code 14,code 2),(code 53,code 26),(code 21,code 34),(code 58,code 26),(code 23,code 3),(code 17,code 48),(code 55,code 52),(code 47,code 48),(code 17,code 26),(code 35,code 48),(code 44,code 27),(code 54,code 34),(code 33,code 10),(code 8,code 34),(code 54,code 48),(code 38,code 34),(code 57,code 12)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_12 28 (by decide +kernel))
private def w777_13 : List Int := [1,6,-1,6,-1,6,1,1,-6,-6,-1,6]
private theorem k777_13 : ClosedSkeleton12 w777_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_13 28 (by decide +kernel))
private def w777_14 : List Int := [-1,-6,-1,-6,1,6,1,1,-6,-6,-1,6]
private theorem k777_14 : ClosedSkeleton12 w777_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_15 : List Int := [-6,1,6,6,1,6,1,1,-6,-6,-1,6]
private theorem k777_15 : ClosedSkeleton12 w777_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w777_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_15 28 (by decide +kernel))
private def w777_16 : List Int := [1,-6,-6,1,6,6,1,1,-6,-6,-1,6]
private theorem k777_16 : ClosedSkeleton12 w777_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w777_17 : List Int := [6,-1,-1,6,6,6,1,1,-6,-6,-1,6]
private theorem k777_17 : ClosedSkeleton12 w777_17 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w777_17 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_17 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w777_17 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_17 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w777_17 28 (by decide +kernel))
def bucket777 : List (List Int) := [w777_0,w777_1,w777_2,w777_3,w777_4,w777_5,w777_6,w777_7,w777_8,w777_9,w777_10,w777_11,w777_12,w777_13,w777_14,w777_15,w777_16,w777_17]
private theorem cov777 : dfaShardWords suffix777 6 = bucket777 := by decide +kernel
theorem close777 (v : List Int) (hv : v ∈ dfaShardWords suffix777 6) : ClosedSkeleton12 v := by
  rw [cov777] at hv
  simp only [bucket777,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k777_0
  · exact hv.symm ▸ k777_1
  · exact hv.symm ▸ k777_2
  · exact hv.symm ▸ k777_3
  · exact hv.symm ▸ k777_4
  · exact hv.symm ▸ k777_5
  · exact hv.symm ▸ k777_6
  · exact hv.symm ▸ k777_7
  · exact hv.symm ▸ k777_8
  · exact hv.symm ▸ k777_9
  · exact hv.symm ▸ k777_10
  · exact hv.symm ▸ k777_11
  · exact hv.symm ▸ k777_12
  · exact hv.symm ▸ k777_13
  · exact hv.symm ▸ k777_14
  · exact hv.symm ▸ k777_15
  · exact hv.symm ▸ k777_16
  · exact hv.symm ▸ k777_17
#print axioms close777
end AK3.Cost13.Batch
