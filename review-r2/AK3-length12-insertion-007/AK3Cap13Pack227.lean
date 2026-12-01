import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix912 : List Int := [1,1,6,-1,6,6]
private def w912_0 : List Int := [-6,-1,6,6,1,1,1,1,6,-1,6,6]
private theorem k912_0 : ClosedSkeleton12 w912_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_1 : List Int := [-1,-6,-6,1,-6,1,1,1,6,-1,6,6]
private theorem k912_1 : ClosedSkeleton12 w912_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_2 : List Int := [-1,-6,-6,1,6,1,1,1,6,-1,6,6]
private theorem k912_2 : ClosedSkeleton12 w912_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_3 : List Int := [6,1,6,-1,-1,-6,1,1,6,-1,6,6]
private theorem k912_3 : ClosedSkeleton12 w912_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_4 : List Int := [-6,-6,1,6,1,-6,1,1,6,-1,6,6]
private theorem k912_4 : ClosedSkeleton12 w912_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w912_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w912_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w912_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w912_4 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w912_4 28 (by decide +kernel))
private def w912_5 : List Int := [-1,6,-1,-6,-6,-6,1,1,6,-1,6,6]
private theorem k912_5 : ClosedSkeleton12 w912_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_6 : List Int := [6,1,-6,-1,-1,6,1,1,6,-1,6,6]
private theorem k912_6 : ClosedSkeleton12 w912_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_7 : List Int := [6,6,1,-6,-1,6,1,1,6,-1,6,6]
private theorem k912_7 : ClosedSkeleton12 w912_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_8 : List Int := [-6,1,-6,1,1,6,1,1,6,-1,6,6]
private theorem k912_8 : ClosedSkeleton12 w912_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_9 : List Int := [-6,-6,1,-6,1,6,1,1,6,-1,6,6]
private theorem k912_9 : ClosedSkeleton12 w912_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_10 : List Int := [-1,-1,6,-1,6,6,1,1,6,-1,6,6]
private theorem k912_10 : ClosedSkeleton12 w912_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_11 : List Int := [-1,6,-1,6,6,6,1,1,6,-1,6,6]
private theorem k912_11 : ClosedSkeleton12 w912_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket912 : List (List Int) := [w912_0,w912_1,w912_2,w912_3,w912_4,w912_5,w912_6,w912_7,w912_8,w912_9,w912_10,w912_11]
private theorem cov912 : dfaShardWords suffix912 6 = bucket912 := by decide +kernel
theorem close912 (v : List Int) (hv : v ∈ dfaShardWords suffix912 6) : ClosedSkeleton12 v := by
  rw [cov912] at hv
  simp only [bucket912,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k912_0
  · exact hv.symm ▸ k912_1
  · exact hv.symm ▸ k912_2
  · exact hv.symm ▸ k912_3
  · exact hv.symm ▸ k912_4
  · exact hv.symm ▸ k912_5
  · exact hv.symm ▸ k912_6
  · exact hv.symm ▸ k912_7
  · exact hv.symm ▸ k912_8
  · exact hv.symm ▸ k912_9
  · exact hv.symm ▸ k912_10
  · exact hv.symm ▸ k912_11
#print axioms close912
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix913 : List Int := [-6,1,6,-1,6,6]
private def w913_0 : List Int := [6,6,-1,-1,-1,-1,-6,1,6,-1,6,6]
private theorem k913_0 : ClosedSkeleton12 w913_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_1 : List Int := [-1,6,6,-1,-1,-1,-6,1,6,-1,6,6]
private theorem k913_1 : ClosedSkeleton12 w913_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_2 : List Int := [-6,-1,6,1,-6,-1,-6,1,6,-1,6,6]
private theorem k913_2 : ClosedSkeleton12 w913_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_3 : List Int := [6,-1,-6,1,6,-1,-6,1,6,-1,6,6]
private theorem k913_3 : ClosedSkeleton12 w913_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_4 : List Int := [6,-1,6,1,6,-1,-6,1,6,-1,6,6]
private theorem k913_4 : ClosedSkeleton12 w913_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_5 : List Int := [-1,-1,-1,6,6,-1,-6,1,6,-1,6,6]
private theorem k913_5 : ClosedSkeleton12 w913_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_6 : List Int := [1,1,1,6,6,-1,-6,1,6,-1,6,6]
private theorem k913_6 : ClosedSkeleton12 w913_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_7 : List Int := [-1,6,6,1,1,1,-6,1,6,-1,6,6]
private theorem k913_7 : ClosedSkeleton12 w913_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_8 : List Int := [-6,-6,-6,-6,1,1,-6,1,6,-1,6,6]
private theorem k913_8 : ClosedSkeleton12 w913_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_9 : List Int := [-6,1,6,-1,-6,1,-6,1,6,-1,6,6]
private theorem k913_9 : ClosedSkeleton12 w913_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_10 : List Int := [-6,1,6,1,-6,1,-6,1,6,-1,6,6]
private theorem k913_10 : ClosedSkeleton12 w913_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_11 : List Int := [6,1,-6,-1,6,1,-6,1,6,-1,6,6]
private theorem k913_11 : ClosedSkeleton12 w913_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_12 : List Int := [-1,-6,1,6,-1,-6,-6,1,6,-1,6,6]
private theorem k913_12 : ClosedSkeleton12 w913_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_13 : List Int := [-6,-6,-6,1,1,-6,-6,1,6,-1,6,6]
private theorem k913_13 : ClosedSkeleton12 w913_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_14 : List Int := [6,6,6,1,1,-6,-6,1,6,-1,6,6]
private theorem k913_14 : ClosedSkeleton12 w913_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_15 : List Int := [1,-6,-1,6,1,-6,-6,1,6,-1,6,6]
private theorem k913_15 : ClosedSkeleton12 w913_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_16 : List Int := [1,-6,1,6,1,-6,-6,1,6,-1,6,6]
private theorem k913_16 : ClosedSkeleton12 w913_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_17 : List Int := [-6,1,1,-6,-6,-6,-6,1,6,-1,6,6]
private theorem k913_17 : ClosedSkeleton12 w913_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w913_18 : List Int := [1,1,-6,-6,-6,-6,-6,1,6,-1,6,6]
private theorem k913_18 : ClosedSkeleton12 w913_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket913 : List (List Int) := [w913_0,w913_1,w913_2,w913_3,w913_4,w913_5,w913_6,w913_7,w913_8,w913_9,w913_10,w913_11,w913_12,w913_13,w913_14,w913_15,w913_16,w913_17,w913_18]
private theorem cov913 : dfaShardWords suffix913 6 = bucket913 := by decide +kernel
theorem close913 (v : List Int) (hv : v ∈ dfaShardWords suffix913 6) : ClosedSkeleton12 v := by
  rw [cov913] at hv
  simp only [bucket913,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k913_0
  · exact hv.symm ▸ k913_1
  · exact hv.symm ▸ k913_2
  · exact hv.symm ▸ k913_3
  · exact hv.symm ▸ k913_4
  · exact hv.symm ▸ k913_5
  · exact hv.symm ▸ k913_6
  · exact hv.symm ▸ k913_7
  · exact hv.symm ▸ k913_8
  · exact hv.symm ▸ k913_9
  · exact hv.symm ▸ k913_10
  · exact hv.symm ▸ k913_11
  · exact hv.symm ▸ k913_12
  · exact hv.symm ▸ k913_13
  · exact hv.symm ▸ k913_14
  · exact hv.symm ▸ k913_15
  · exact hv.symm ▸ k913_16
  · exact hv.symm ▸ k913_17
  · exact hv.symm ▸ k913_18
#print axioms close913
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix914 : List Int := [6,1,6,-1,6,6]
private def w914_0 : List Int := [6,-1,-6,1,-6,-1,6,1,6,-1,6,6]
private theorem k914_0 : ClosedSkeleton12 w914_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w914_1 : List Int := [6,-1,6,1,-6,-1,6,1,6,-1,6,6]
private theorem k914_1 : ClosedSkeleton12 w914_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_1 28 (by decide +kernel))
private def w914_2 : List Int := [-1,-6,-1,-1,6,-1,6,1,6,-1,6,6]
private theorem k914_2 : ClosedSkeleton12 w914_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w914_3 : List Int := [6,1,6,-1,-6,1,6,1,6,-1,6,6]
private theorem k914_3 : ClosedSkeleton12 w914_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_3 28 (by decide +kernel))
private def w914_4 : List Int := [1,-6,-1,-1,6,1,6,1,6,-1,6,6]
private theorem k914_4 : ClosedSkeleton12 w914_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w914_5 : List Int := [1,-6,1,1,6,1,6,1,6,-1,6,6]
private theorem k914_5 : ClosedSkeleton12 w914_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_5 28 (by decide +kernel))
private def w914_6 : List Int := [-6,-1,-1,-1,-1,6,6,1,6,-1,6,6]
private theorem k914_6 : ClosedSkeleton12 w914_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 28 (by decide +kernel))
def bucket914 : List (List Int) := [w914_0,w914_1,w914_2,w914_3,w914_4,w914_5,w914_6]
private theorem cov914 : dfaShardWords suffix914 6 = bucket914 := by decide +kernel
theorem close914 (v : List Int) (hv : v ∈ dfaShardWords suffix914 6) : ClosedSkeleton12 v := by
  rw [cov914] at hv
  simp only [bucket914,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k914_0
  · exact hv.symm ▸ k914_1
  · exact hv.symm ▸ k914_2
  · exact hv.symm ▸ k914_3
  · exact hv.symm ▸ k914_4
  · exact hv.symm ▸ k914_5
  · exact hv.symm ▸ k914_6
#print axioms close914
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix915 : List Int := [-1,6,6,-1,6,6]
private def w915_0 : List Int := [-1,6,-1,-1,-1,-1,-1,6,6,-1,6,6]
private theorem k915_0 : ClosedSkeleton12 w915_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_1 : List Int := [-6,-6,-6,-1,6,-1,-1,6,6,-1,6,6]
private theorem k915_1 : ClosedSkeleton12 w915_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_2 : List Int := [6,6,6,-1,6,-1,-1,6,6,-1,6,6]
private theorem k915_2 : ClosedSkeleton12 w915_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_3 : List Int := [-1,-1,-6,-6,-1,-6,-1,6,6,-1,6,6]
private theorem k915_3 : ClosedSkeleton12 w915_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_4 : List Int := [1,-6,-6,1,1,-6,-1,6,6,-1,6,6]
private theorem k915_4 : ClosedSkeleton12 w915_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_5 : List Int := [6,-1,-1,6,1,-6,-1,6,6,-1,6,6]
private theorem k915_5 : ClosedSkeleton12 w915_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_6 : List Int := [-6,1,-6,-1,-6,-6,-1,6,6,-1,6,6]
private theorem k915_6 : ClosedSkeleton12 w915_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_7 : List Int := [6,1,-6,1,-6,-6,-1,6,6,-1,6,6]
private theorem k915_7 : ClosedSkeleton12 w915_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_8 : List Int := [-6,-1,-1,-6,-1,6,-1,6,6,-1,6,6]
private theorem k915_8 : ClosedSkeleton12 w915_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_9 : List Int := [6,-1,-1,-6,1,6,-1,6,6,-1,6,6]
private theorem k915_9 : ClosedSkeleton12 w915_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_10 : List Int := [1,6,1,1,6,6,-1,6,6,-1,6,6]
private theorem k915_10 : ClosedSkeleton12 w915_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w915_11 : List Int := [6,1,6,1,6,6,-1,6,6,-1,6,6]
private theorem k915_11 : ClosedSkeleton12 w915_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket915 : List (List Int) := [w915_0,w915_1,w915_2,w915_3,w915_4,w915_5,w915_6,w915_7,w915_8,w915_9,w915_10,w915_11]
private theorem cov915 : dfaShardWords suffix915 6 = bucket915 := by decide +kernel
theorem close915 (v : List Int) (hv : v ∈ dfaShardWords suffix915 6) : ClosedSkeleton12 v := by
  rw [cov915] at hv
  simp only [bucket915,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k915_0
  · exact hv.symm ▸ k915_1
  · exact hv.symm ▸ k915_2
  · exact hv.symm ▸ k915_3
  · exact hv.symm ▸ k915_4
  · exact hv.symm ▸ k915_5
  · exact hv.symm ▸ k915_6
  · exact hv.symm ▸ k915_7
  · exact hv.symm ▸ k915_8
  · exact hv.symm ▸ k915_9
  · exact hv.symm ▸ k915_10
  · exact hv.symm ▸ k915_11
#print axioms close915
end AK3.Cost13.Batch
