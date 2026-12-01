import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix527 : List Int := [-6,-6,1,-6,-1,-6]
private def w527_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,1,-6,-1,-6]
private theorem k527_0 : ClosedSkeleton12 w527_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,1,-6,-1,-6]
private theorem k527_1 : ClosedSkeleton12 w527_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w527_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_1 28 (by decide +kernel))
private def w527_2 : List Int := [-1,6,6,1,6,-1,-6,-6,1,-6,-1,-6]
private theorem k527_2 : ClosedSkeleton12 w527_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_3 : List Int := [-1,-6,1,6,1,1,-6,-6,1,-6,-1,-6]
private theorem k527_3 : ClosedSkeleton12 w527_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w527_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_3 28 (by decide +kernel))
private def w527_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,1,-6,-1,-6]
private theorem k527_4 : ClosedSkeleton12 w527_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_5 : List Int := [1,6,6,-1,6,1,-6,-6,1,-6,-1,-6]
private theorem k527_5 : ClosedSkeleton12 w527_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_6 : List Int := [1,6,6,1,6,1,-6,-6,1,-6,-1,-6]
private theorem k527_6 : ClosedSkeleton12 w527_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w527_7 : List Int := [-1,-1,6,6,6,1,-6,-6,1,-6,-1,-6]
private theorem k527_7 : ClosedSkeleton12 w527_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w527_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_7 28 (by decide +kernel))
private def w527_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,1,-6,-1,-6]
private theorem k527_8 : ClosedSkeleton12 w527_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w527_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w527_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w527_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w527_8 28 gates3 roots3) links3 (by decide +kernel)))
private def w527_9 : List Int := [-1,6,1,1,1,-6,-6,-6,1,-6,-1,-6]
private theorem k527_9 : ClosedSkeleton12 w527_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket527 : List (List Int) := [w527_0,w527_1,w527_2,w527_3,w527_4,w527_5,w527_6,w527_7,w527_8,w527_9]
private theorem cov527 : dfaShardWords suffix527 6 = bucket527 := by decide +kernel
theorem close527 (v : List Int) (hv : v ∈ dfaShardWords suffix527 6) : ClosedSkeleton12 v := by
  rw [cov527] at hv
  simp only [bucket527,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k527_0
  · exact hv.symm ▸ k527_1
  · exact hv.symm ▸ k527_2
  · exact hv.symm ▸ k527_3
  · exact hv.symm ▸ k527_4
  · exact hv.symm ▸ k527_5
  · exact hv.symm ▸ k527_6
  · exact hv.symm ▸ k527_7
  · exact hv.symm ▸ k527_8
  · exact hv.symm ▸ k527_9
#print axioms close527
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix528 : List Int := [-1,6,1,-6,-1,-6]
private def w528_0 : List Int := [-1,-6,-6,-6,-1,-1,-1,6,1,-6,-1,-6]
private theorem k528_0 : ClosedSkeleton12 w528_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_1 : List Int := [6,6,-1,6,-1,-1,-1,6,1,-6,-1,-6]
private theorem k528_1 : ClosedSkeleton12 w528_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_2 : List Int := [-1,6,6,6,-1,-1,-1,6,1,-6,-1,-6]
private theorem k528_2 : ClosedSkeleton12 w528_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_3 : List Int := [1,-6,-1,-6,-6,-1,-1,6,1,-6,-1,-6]
private theorem k528_3 : ClosedSkeleton12 w528_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w528_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 28 (by decide +kernel))
private def w528_4 : List Int := [1,-6,1,-6,-6,-1,-1,6,1,-6,-1,-6]
private theorem k528_4 : ClosedSkeleton12 w528_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_5 : List Int := [-1,-1,-6,-1,6,-1,-1,6,1,-6,-1,-6]
private theorem k528_5 : ClosedSkeleton12 w528_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_6 : List Int := [-1,-1,-6,1,6,-1,-1,6,1,-6,-1,-6]
private theorem k528_6 : ClosedSkeleton12 w528_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_7 : List Int := [-6,-6,-1,-1,-1,-6,-1,6,1,-6,-1,-6]
private theorem k528_7 : ClosedSkeleton12 w528_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_8 : List Int := [-6,-6,1,1,1,-6,-1,6,1,-6,-1,-6]
private theorem k528_8 : ClosedSkeleton12 w528_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_9 : List Int := [6,1,1,-6,1,-6,-1,6,1,-6,-1,-6]
private theorem k528_9 : ClosedSkeleton12 w528_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w528_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w528_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_9 28 (by decide +kernel))
private def w528_10 : List Int := [6,1,1,6,1,-6,-1,6,1,-6,-1,-6]
private theorem k528_10 : ClosedSkeleton12 w528_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_11 : List Int := [-1,-6,-1,-1,-6,-6,-1,6,1,-6,-1,-6]
private theorem k528_11 : ClosedSkeleton12 w528_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_12 : List Int := [-1,-1,-1,-6,-6,-6,-1,6,1,-6,-1,-6]
private theorem k528_12 : ClosedSkeleton12 w528_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_13 : List Int := [1,1,1,-6,-6,-6,-1,6,1,-6,-1,-6]
private theorem k528_13 : ClosedSkeleton12 w528_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_14 : List Int := [6,6,-1,-1,-1,6,-1,6,1,-6,-1,-6]
private theorem k528_14 : ClosedSkeleton12 w528_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_15 : List Int := [-1,6,6,-1,-1,6,-1,6,1,-6,-1,-6]
private theorem k528_15 : ClosedSkeleton12 w528_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_16 : List Int := [6,6,1,1,1,6,-1,6,1,-6,-1,-6]
private theorem k528_16 : ClosedSkeleton12 w528_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_17 : List Int := [1,1,6,6,1,6,-1,6,1,-6,-1,-6]
private theorem k528_17 : ClosedSkeleton12 w528_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_18 : List Int := [6,-1,-6,1,6,6,-1,6,1,-6,-1,-6]
private theorem k528_18 : ClosedSkeleton12 w528_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_19 : List Int := [6,-1,6,1,6,6,-1,6,1,-6,-1,-6]
private theorem k528_19 : ClosedSkeleton12 w528_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_20 : List Int := [-1,-1,-1,6,6,6,-1,6,1,-6,-1,-6]
private theorem k528_20 : ClosedSkeleton12 w528_20 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_21 : List Int := [1,1,1,6,6,6,-1,6,1,-6,-1,-6]
private theorem k528_21 : ClosedSkeleton12 w528_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket528 : List (List Int) := [w528_0,w528_1,w528_2,w528_3,w528_4,w528_5,w528_6,w528_7,w528_8,w528_9,w528_10,w528_11,w528_12,w528_13,w528_14,w528_15,w528_16,w528_17,w528_18,w528_19,w528_20,w528_21]
private theorem cov528 : dfaShardWords suffix528 6 = bucket528 := by decide +kernel
theorem close528 (v : List Int) (hv : v ∈ dfaShardWords suffix528 6) : ClosedSkeleton12 v := by
  rw [cov528] at hv
  simp only [bucket528,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k528_0
  · exact hv.symm ▸ k528_1
  · exact hv.symm ▸ k528_2
  · exact hv.symm ▸ k528_3
  · exact hv.symm ▸ k528_4
  · exact hv.symm ▸ k528_5
  · exact hv.symm ▸ k528_6
  · exact hv.symm ▸ k528_7
  · exact hv.symm ▸ k528_8
  · exact hv.symm ▸ k528_9
  · exact hv.symm ▸ k528_10
  · exact hv.symm ▸ k528_11
  · exact hv.symm ▸ k528_12
  · exact hv.symm ▸ k528_13
  · exact hv.symm ▸ k528_14
  · exact hv.symm ▸ k528_15
  · exact hv.symm ▸ k528_16
  · exact hv.symm ▸ k528_17
  · exact hv.symm ▸ k528_18
  · exact hv.symm ▸ k528_19
  · exact hv.symm ▸ k528_20
  · exact hv.symm ▸ k528_21
#print axioms close528
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix529 : List Int := [1,6,1,-6,-1,-6]
private def w529_0 : List Int := [-1,-6,-6,-6,1,1,1,6,1,-6,-1,-6]
private theorem k529_0 : ClosedSkeleton12 w529_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_1 : List Int := [6,6,-1,6,1,1,1,6,1,-6,-1,-6]
private theorem k529_1 : ClosedSkeleton12 w529_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_1 28 (by decide +kernel))
private def w529_2 : List Int := [-1,6,6,6,1,1,1,6,1,-6,-1,-6]
private theorem k529_2 : ClosedSkeleton12 w529_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w529_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_2 28 (by decide +kernel))
private def w529_3 : List Int := [6,-1,-1,-1,-6,1,1,6,1,-6,-1,-6]
private theorem k529_3 : ClosedSkeleton12 w529_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_4 : List Int := [6,1,1,1,-6,1,1,6,1,-6,-1,-6]
private theorem k529_4 : ClosedSkeleton12 w529_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_5 : List Int := [-1,-6,1,-6,-6,1,1,6,1,-6,-1,-6]
private theorem k529_5 : ClosedSkeleton12 w529_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w529_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_5 28 (by decide +kernel))
private def w529_6 : List Int := [-6,-1,-1,-1,6,1,1,6,1,-6,-1,-6]
private theorem k529_6 : ClosedSkeleton12 w529_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_7 : List Int := [-6,1,1,1,6,1,1,6,1,-6,-1,-6]
private theorem k529_7 : ClosedSkeleton12 w529_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_8 : List Int := [1,1,-6,1,6,1,1,6,1,-6,-1,-6]
private theorem k529_8 : ClosedSkeleton12 w529_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_9 : List Int := [6,-1,-1,6,-1,-6,1,6,1,-6,-1,-6]
private theorem k529_9 : ClosedSkeleton12 w529_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_10 : List Int := [1,-6,-1,-1,-6,-6,1,6,1,-6,-1,-6]
private theorem k529_10 : ClosedSkeleton12 w529_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_11 : List Int := [1,-6,1,1,-6,-6,1,6,1,-6,-1,-6]
private theorem k529_11 : ClosedSkeleton12 w529_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_12 : List Int := [1,6,6,-1,-1,6,1,6,1,-6,-1,-6]
private theorem k529_12 : ClosedSkeleton12 w529_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w529_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_12 28 (by decide +kernel))
private def w529_13 : List Int := [-1,-1,6,6,-1,6,1,6,1,-6,-1,-6]
private theorem k529_13 : ClosedSkeleton12 w529_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_14 : List Int := [1,6,6,1,1,6,1,6,1,-6,-1,-6]
private theorem k529_14 : ClosedSkeleton12 w529_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w529_15 : List Int := [-1,-1,6,6,1,6,1,6,1,-6,-1,-6]
private theorem k529_15 : ClosedSkeleton12 w529_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w529_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w529_15 28 (by decide +kernel))
private def w529_16 : List Int := [6,1,6,-1,6,6,1,6,1,-6,-1,-6]
private theorem k529_16 : ClosedSkeleton12 w529_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket529 : List (List Int) := [w529_0,w529_1,w529_2,w529_3,w529_4,w529_5,w529_6,w529_7,w529_8,w529_9,w529_10,w529_11,w529_12,w529_13,w529_14,w529_15,w529_16]
private theorem cov529 : dfaShardWords suffix529 6 = bucket529 := by decide +kernel
theorem close529 (v : List Int) (hv : v ∈ dfaShardWords suffix529 6) : ClosedSkeleton12 v := by
  rw [cov529] at hv
  simp only [bucket529,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k529_0
  · exact hv.symm ▸ k529_1
  · exact hv.symm ▸ k529_2
  · exact hv.symm ▸ k529_3
  · exact hv.symm ▸ k529_4
  · exact hv.symm ▸ k529_5
  · exact hv.symm ▸ k529_6
  · exact hv.symm ▸ k529_7
  · exact hv.symm ▸ k529_8
  · exact hv.symm ▸ k529_9
  · exact hv.symm ▸ k529_10
  · exact hv.symm ▸ k529_11
  · exact hv.symm ▸ k529_12
  · exact hv.symm ▸ k529_13
  · exact hv.symm ▸ k529_14
  · exact hv.symm ▸ k529_15
  · exact hv.symm ▸ k529_16
#print axioms close529
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix530 : List Int := [6,6,1,-6,-1,-6]
private def w530_0 : List Int := [1,1,-6,-1,-1,-1,6,6,1,-6,-1,-6]
private theorem k530_0 : ClosedSkeleton12 w530_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_1 : List Int := [6,6,6,6,6,-1,6,6,1,-6,-1,-6]
private theorem k530_1 : ClosedSkeleton12 w530_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w530_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 28 (by decide +kernel))
private def w530_2 : List Int := [-6,1,1,1,1,1,6,6,1,-6,-1,-6]
private theorem k530_2 : ClosedSkeleton12 w530_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_3 : List Int := [1,1,-6,1,1,1,6,6,1,-6,-1,-6]
private theorem k530_3 : ClosedSkeleton12 w530_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w530_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w530_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_3 28 (by decide +kernel))
private def w530_4 : List Int := [-1,6,-1,-1,-1,6,6,6,1,-6,-1,-6]
private theorem k530_4 : ClosedSkeleton12 w530_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w530_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w530_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_4 28 (by decide +kernel))
private def w530_5 : List Int := [-1,6,1,1,1,6,6,6,1,-6,-1,-6]
private theorem k530_5 : ClosedSkeleton12 w530_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_6 : List Int := [-6,-6,-6,-1,6,6,6,6,1,-6,-1,-6]
private theorem k530_6 : ClosedSkeleton12 w530_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_7 : List Int := [6,6,6,-1,6,6,6,6,1,-6,-1,-6]
private theorem k530_7 : ClosedSkeleton12 w530_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket530 : List (List Int) := [w530_0,w530_1,w530_2,w530_3,w530_4,w530_5,w530_6,w530_7]
private theorem cov530 : dfaShardWords suffix530 6 = bucket530 := by decide +kernel
theorem close530 (v : List Int) (hv : v ∈ dfaShardWords suffix530 6) : ClosedSkeleton12 v := by
  rw [cov530] at hv
  simp only [bucket530,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k530_0
  · exact hv.symm ▸ k530_1
  · exact hv.symm ▸ k530_2
  · exact hv.symm ▸ k530_3
  · exact hv.symm ▸ k530_4
  · exact hv.symm ▸ k530_5
  · exact hv.symm ▸ k530_6
  · exact hv.symm ▸ k530_7
#print axioms close530
end AK3.Cost13.Batch
