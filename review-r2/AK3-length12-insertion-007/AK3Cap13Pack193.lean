import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix776 : List Int := [6,-1,-6,-6,-1,6]
private def w776_0 : List Int := [6,1,-6,-1,-1,-1,6,-1,-6,-6,-1,6]
private theorem k776_0 : ClosedSkeleton12 w776_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_1 : List Int := [6,6,1,-6,-1,-1,6,-1,-6,-6,-1,6]
private theorem k776_1 : ClosedSkeleton12 w776_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_2 : List Int := [1,1,6,-1,-6,-1,6,-1,-6,-6,-1,6]
private theorem k776_2 : ClosedSkeleton12 w776_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_3 : List Int := [1,6,-1,-6,-6,-1,6,-1,-6,-6,-1,6]
private theorem k776_3 : ClosedSkeleton12 w776_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_4 : List Int := [-1,-1,6,-1,6,-1,6,-1,-6,-6,-1,6]
private theorem k776_4 : ClosedSkeleton12 w776_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_5 : List Int := [-1,6,-1,6,6,-1,6,-1,-6,-6,-1,6]
private theorem k776_5 : ClosedSkeleton12 w776_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_5 28 (by decide +kernel))
private def w776_6 : List Int := [6,1,-6,1,1,1,6,-1,-6,-6,-1,6]
private theorem k776_6 : ClosedSkeleton12 w776_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_7 : List Int := [1,1,-6,-1,-6,1,6,-1,-6,-6,-1,6]
private theorem k776_7 : ClosedSkeleton12 w776_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_7 28 (by decide +kernel))
private def w776_8 : List Int := [-1,-6,-1,6,6,1,6,-1,-6,-6,-1,6]
private theorem k776_8 : ClosedSkeleton12 w776_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_9 : List Int := [1,-6,-6,-1,-1,6,6,-1,-6,-6,-1,6]
private theorem k776_9 : ClosedSkeleton12 w776_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_10 : List Int := [-1,-1,-6,-6,1,6,6,-1,-6,-6,-1,6]
private theorem k776_10 : ClosedSkeleton12 w776_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_11 : List Int := [6,-1,-6,-1,6,6,6,-1,-6,-6,-1,6]
private theorem k776_11 : ClosedSkeleton12 w776_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_11 28 (by decide +kernel))
private def w776_12 : List Int := [6,-1,6,-1,6,6,6,-1,-6,-6,-1,6]
private theorem k776_12 : ClosedSkeleton12 w776_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket776 : List (List Int) := [w776_0,w776_1,w776_2,w776_3,w776_4,w776_5,w776_6,w776_7,w776_8,w776_9,w776_10,w776_11,w776_12]
private theorem cov776 : dfaShardWords suffix776 6 = bucket776 := by decide +kernel
theorem close776 (v : List Int) (hv : v ∈ dfaShardWords suffix776 6) : ClosedSkeleton12 v := by
  rw [cov776] at hv
  simp only [bucket776,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k776_0
  · exact hv.symm ▸ k776_1
  · exact hv.symm ▸ k776_2
  · exact hv.symm ▸ k776_3
  · exact hv.symm ▸ k776_4
  · exact hv.symm ▸ k776_5
  · exact hv.symm ▸ k776_6
  · exact hv.symm ▸ k776_7
  · exact hv.symm ▸ k776_8
  · exact hv.symm ▸ k776_9
  · exact hv.symm ▸ k776_10
  · exact hv.symm ▸ k776_11
  · exact hv.symm ▸ k776_12
#print axioms close776
end AK3.Cost13.Batch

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

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix778 : List Int := [-6,1,-6,-6,-1,6]
private def w778_0 : List Int := [6,-1,-6,-1,-1,-1,-6,1,-6,-6,-1,6]
private theorem k778_0 : ClosedSkeleton12 w778_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_1 : List Int := [6,-1,6,-1,-1,-1,-6,1,-6,-6,-1,6]
private theorem k778_1 : ClosedSkeleton12 w778_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,1,-6,-6,-1,6]
private theorem k778_2 : ClosedSkeleton12 w778_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_3 : List Int := [-6,1,1,1,-6,-1,-6,1,-6,-6,-1,6]
private theorem k778_3 : ClosedSkeleton12 w778_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w778_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_3 28 (by decide +kernel))
private def w778_4 : List Int := [1,1,-6,1,-6,-1,-6,1,-6,-6,-1,6]
private theorem k778_4 : ClosedSkeleton12 w778_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_5 : List Int := [-1,-6,1,6,6,-1,-6,1,-6,-6,-1,6]
private theorem k778_5 : ClosedSkeleton12 w778_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_6 : List Int := [6,-1,-6,1,1,1,-6,1,-6,-6,-1,6]
private theorem k778_6 : ClosedSkeleton12 w778_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_7 : List Int := [6,-1,6,1,1,1,-6,1,-6,-6,-1,6]
private theorem k778_7 : ClosedSkeleton12 w778_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w778_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_7 28 (by decide +kernel))
private def w778_8 : List Int := [-1,-1,-1,6,1,1,-6,1,-6,-6,-1,6]
private theorem k778_8 : ClosedSkeleton12 w778_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_9 : List Int := [1,1,1,6,1,1,-6,1,-6,-6,-1,6]
private theorem k778_9 : ClosedSkeleton12 w778_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w778_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w778_9 28 (by decide +kernel))
private def w778_10 : List Int := [-1,-1,6,1,-6,1,-6,1,-6,-6,-1,6]
private theorem k778_10 : ClosedSkeleton12 w778_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_11 : List Int := [6,1,-6,-6,-6,1,-6,1,-6,-6,-1,6]
private theorem k778_11 : ClosedSkeleton12 w778_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_12 : List Int := [1,6,1,6,6,1,-6,1,-6,-6,-1,6]
private theorem k778_12 : ClosedSkeleton12 w778_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_13 : List Int := [6,1,6,6,6,1,-6,1,-6,-6,-1,6]
private theorem k778_13 : ClosedSkeleton12 w778_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_14 : List Int := [6,6,6,6,-1,-6,-6,1,-6,-6,-1,6]
private theorem k778_14 : ClosedSkeleton12 w778_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w778_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,1,-6,-6,-1,6]
private theorem k778_15 : ClosedSkeleton12 w778_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket778 : List (List Int) := [w778_0,w778_1,w778_2,w778_3,w778_4,w778_5,w778_6,w778_7,w778_8,w778_9,w778_10,w778_11,w778_12,w778_13,w778_14,w778_15]
private theorem cov778 : dfaShardWords suffix778 6 = bucket778 := by decide +kernel
theorem close778 (v : List Int) (hv : v ∈ dfaShardWords suffix778 6) : ClosedSkeleton12 v := by
  rw [cov778] at hv
  simp only [bucket778,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k778_0
  · exact hv.symm ▸ k778_1
  · exact hv.symm ▸ k778_2
  · exact hv.symm ▸ k778_3
  · exact hv.symm ▸ k778_4
  · exact hv.symm ▸ k778_5
  · exact hv.symm ▸ k778_6
  · exact hv.symm ▸ k778_7
  · exact hv.symm ▸ k778_8
  · exact hv.symm ▸ k778_9
  · exact hv.symm ▸ k778_10
  · exact hv.symm ▸ k778_11
  · exact hv.symm ▸ k778_12
  · exact hv.symm ▸ k778_13
  · exact hv.symm ▸ k778_14
  · exact hv.symm ▸ k778_15
#print axioms close778
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix779 : List Int := [6,1,-6,-6,-1,6]
private def w779_0 : List Int := [6,-1,-6,-1,-1,-1,6,1,-6,-6,-1,6]
private theorem k779_0 : ClosedSkeleton12 w779_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_1 : List Int := [6,-1,6,-1,-1,-1,6,1,-6,-6,-1,6]
private theorem k779_1 : ClosedSkeleton12 w779_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_1 28 (by decide +kernel))
private def w779_2 : List Int := [-6,-1,-1,-1,-6,-1,6,1,-6,-6,-1,6]
private theorem k779_2 : ClosedSkeleton12 w779_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_2 28 (by decide +kernel))
private def w779_3 : List Int := [-6,1,1,1,-6,-1,6,1,-6,-6,-1,6]
private theorem k779_3 : ClosedSkeleton12 w779_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_4 : List Int := [1,1,-6,1,-6,-1,6,1,-6,-6,-1,6]
private theorem k779_4 : ClosedSkeleton12 w779_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_5 : List Int := [-1,-6,1,6,6,-1,6,1,-6,-6,-1,6]
private theorem k779_5 : ClosedSkeleton12 w779_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_6 : List Int := [6,-1,-6,1,1,1,6,1,-6,-6,-1,6]
private theorem k779_6 : ClosedSkeleton12 w779_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_6 28 (by decide +kernel))
private def w779_7 : List Int := [6,-1,6,1,1,1,6,1,-6,-6,-1,6]
private theorem k779_7 : ClosedSkeleton12 w779_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_8 : List Int := [-1,-1,-1,6,1,1,6,1,-6,-6,-1,6]
private theorem k779_8 : ClosedSkeleton12 w779_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_9 : List Int := [1,1,1,6,1,1,6,1,-6,-6,-1,6]
private theorem k779_9 : ClosedSkeleton12 w779_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_10 : List Int := [-1,-1,6,1,-6,1,6,1,-6,-6,-1,6]
private theorem k779_10 : ClosedSkeleton12 w779_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_11 : List Int := [6,1,-6,-6,-6,1,6,1,-6,-6,-1,6]
private theorem k779_11 : ClosedSkeleton12 w779_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_12 : List Int := [1,6,1,6,6,1,6,1,-6,-6,-1,6]
private theorem k779_12 : ClosedSkeleton12 w779_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_12 28 (by decide +kernel))
private def w779_13 : List Int := [6,1,6,6,6,1,6,1,-6,-6,-1,6]
private theorem k779_13 : ClosedSkeleton12 w779_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_14 : List Int := [6,6,6,6,-1,6,6,1,-6,-6,-1,6]
private theorem k779_14 : ClosedSkeleton12 w779_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_15 : List Int := [-6,-6,-1,6,6,6,6,1,-6,-6,-1,6]
private theorem k779_15 : ClosedSkeleton12 w779_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_15 28 (by decide +kernel))
def bucket779 : List (List Int) := [w779_0,w779_1,w779_2,w779_3,w779_4,w779_5,w779_6,w779_7,w779_8,w779_9,w779_10,w779_11,w779_12,w779_13,w779_14,w779_15]
private theorem cov779 : dfaShardWords suffix779 6 = bucket779 := by decide +kernel
theorem close779 (v : List Int) (hv : v ∈ dfaShardWords suffix779 6) : ClosedSkeleton12 v := by
  rw [cov779] at hv
  simp only [bucket779,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k779_0
  · exact hv.symm ▸ k779_1
  · exact hv.symm ▸ k779_2
  · exact hv.symm ▸ k779_3
  · exact hv.symm ▸ k779_4
  · exact hv.symm ▸ k779_5
  · exact hv.symm ▸ k779_6
  · exact hv.symm ▸ k779_7
  · exact hv.symm ▸ k779_8
  · exact hv.symm ▸ k779_9
  · exact hv.symm ▸ k779_10
  · exact hv.symm ▸ k779_11
  · exact hv.symm ▸ k779_12
  · exact hv.symm ▸ k779_13
  · exact hv.symm ▸ k779_14
  · exact hv.symm ▸ k779_15
#print axioms close779
end AK3.Cost13.Batch
