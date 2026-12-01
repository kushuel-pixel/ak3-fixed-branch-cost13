import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix964 : List Int := [-6,-1,6,6,6,6]
private def w964_0 : List Int := [-6,-6,-6,-1,-1,-1,-6,-1,6,6,6,6]
private theorem k964_0 : ClosedSkeleton12 w964_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_1 : List Int := [6,6,6,-1,-1,-1,-6,-1,6,6,6,6]
private theorem k964_1 : ClosedSkeleton12 w964_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_2 : List Int := [-6,-1,-6,-6,-1,-1,-6,-1,6,6,6,6]
private theorem k964_2 : ClosedSkeleton12 w964_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 28 (by decide +kernel))
private def w964_3 : List Int := [-1,-1,-6,-6,-6,-1,-6,-1,6,6,6,6]
private theorem k964_3 : ClosedSkeleton12 w964_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_4 : List Int := [1,6,6,-1,6,-1,-6,-1,6,6,6,6]
private theorem k964_4 : ClosedSkeleton12 w964_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_5 : List Int := [1,6,6,1,6,-1,-6,-1,6,6,6,6]
private theorem k964_5 : ClosedSkeleton12 w964_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_6 : List Int := [-1,-1,6,6,6,-1,-6,-1,6,6,6,6]
private theorem k964_6 : ClosedSkeleton12 w964_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_7 : List Int := [-6,-6,-6,1,1,1,-6,-1,6,6,6,6]
private theorem k964_7 : ClosedSkeleton12 w964_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 28 (by decide +kernel))
private def w964_8 : List Int := [6,6,6,1,1,1,-6,-1,6,6,6,6]
private theorem k964_8 : ClosedSkeleton12 w964_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_9 : List Int := [1,-6,-1,6,1,1,-6,-1,6,6,6,6]
private theorem k964_9 : ClosedSkeleton12 w964_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w964_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_9 28 (by decide +kernel))
private def w964_10 : List Int := [1,-6,1,6,1,1,-6,-1,6,6,6,6]
private theorem k964_10 : ClosedSkeleton12 w964_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_11 : List Int := [-6,1,1,-6,-6,1,-6,-1,6,6,6,6]
private theorem k964_11 : ClosedSkeleton12 w964_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_12 : List Int := [1,1,-6,-6,-6,1,-6,-1,6,6,6,6]
private theorem k964_12 : ClosedSkeleton12 w964_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w964_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_12 28 (by decide +kernel))
private def w964_13 : List Int := [6,6,1,1,6,1,-6,-1,6,6,6,6]
private theorem k964_13 : ClosedSkeleton12 w964_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_14 : List Int := [1,1,6,6,6,1,-6,-1,6,6,6,6]
private theorem k964_14 : ClosedSkeleton12 w964_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_15 : List Int := [6,-1,-6,-1,-1,-6,-6,-1,6,6,6,6]
private theorem k964_15 : ClosedSkeleton12 w964_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_16 : List Int := [6,-1,6,-1,-1,-6,-6,-1,6,6,6,6]
private theorem k964_16 : ClosedSkeleton12 w964_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_17 : List Int := [-6,-6,-1,-6,1,-6,-6,-1,6,6,6,6]
private theorem k964_17 : ClosedSkeleton12 w964_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_18 : List Int := [-6,-6,-1,6,1,-6,-6,-1,6,6,6,6]
private theorem k964_18 : ClosedSkeleton12 w964_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_19 : List Int := [-6,-1,-1,-1,-6,-6,-6,-1,6,6,6,6]
private theorem k964_19 : ClosedSkeleton12 w964_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_20 : List Int := [-6,1,1,1,-6,-6,-6,-1,6,6,6,6]
private theorem k964_20 : ClosedSkeleton12 w964_20 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_21 : List Int := [1,1,-6,1,-6,-6,-6,-1,6,6,6,6]
private theorem k964_21 : ClosedSkeleton12 w964_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket964 : List (List Int) := [w964_0,w964_1,w964_2,w964_3,w964_4,w964_5,w964_6,w964_7,w964_8,w964_9,w964_10,w964_11,w964_12,w964_13,w964_14,w964_15,w964_16,w964_17,w964_18,w964_19,w964_20,w964_21]
private theorem cov964 : dfaShardWords suffix964 6 = bucket964 := by decide +kernel
theorem close964 (v : List Int) (hv : v ∈ dfaShardWords suffix964 6) : ClosedSkeleton12 v := by
  rw [cov964] at hv
  simp only [bucket964,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k964_0
  · exact hv.symm ▸ k964_1
  · exact hv.symm ▸ k964_2
  · exact hv.symm ▸ k964_3
  · exact hv.symm ▸ k964_4
  · exact hv.symm ▸ k964_5
  · exact hv.symm ▸ k964_6
  · exact hv.symm ▸ k964_7
  · exact hv.symm ▸ k964_8
  · exact hv.symm ▸ k964_9
  · exact hv.symm ▸ k964_10
  · exact hv.symm ▸ k964_11
  · exact hv.symm ▸ k964_12
  · exact hv.symm ▸ k964_13
  · exact hv.symm ▸ k964_14
  · exact hv.symm ▸ k964_15
  · exact hv.symm ▸ k964_16
  · exact hv.symm ▸ k964_17
  · exact hv.symm ▸ k964_18
  · exact hv.symm ▸ k964_19
  · exact hv.symm ▸ k964_20
  · exact hv.symm ▸ k964_21
#print axioms close964
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix965 : List Int := [6,-1,6,6,6,6]
private def w965_0 : List Int := [6,-1,-6,-6,-1,-1,6,-1,6,6,6,6]
private theorem k965_0 : ClosedSkeleton12 w965_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_1 : List Int := [6,-1,6,6,-1,-1,6,-1,6,6,6,6]
private theorem k965_1 : ClosedSkeleton12 w965_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w965_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w965_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_1 28 (by decide +kernel))
private def w965_2 : List Int := [1,-6,-6,1,-6,-1,6,-1,6,6,6,6]
private theorem k965_2 : ClosedSkeleton12 w965_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_3 : List Int := [1,6,1,-6,1,1,6,-1,6,6,6,6]
private theorem k965_3 : ClosedSkeleton12 w965_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_4 : List Int := [-6,-6,1,1,-6,1,6,-1,6,6,6,6]
private theorem k965_4 : ClosedSkeleton12 w965_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_5 : List Int := [6,1,1,-6,-6,1,6,-1,6,6,6,6]
private theorem k965_5 : ClosedSkeleton12 w965_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_6 : List Int := [-6,-6,1,1,6,1,6,-1,6,6,6,6]
private theorem k965_6 : ClosedSkeleton12 w965_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_7 : List Int := [6,1,1,6,6,1,6,-1,6,6,6,6]
private theorem k965_7 : ClosedSkeleton12 w965_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_8 : List Int := [-6,-1,6,-1,-1,6,6,-1,6,6,6,6]
private theorem k965_8 : ClosedSkeleton12 w965_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_9 : List Int := [1,-6,-6,-6,-1,6,6,-1,6,6,6,6]
private theorem k965_9 : ClosedSkeleton12 w965_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_10 : List Int := [1,6,6,6,-1,6,6,-1,6,6,6,6]
private theorem k965_10 : ClosedSkeleton12 w965_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_11 : List Int := [-1,-6,-6,-6,1,6,6,-1,6,6,6,6]
private theorem k965_11 : ClosedSkeleton12 w965_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_12 : List Int := [6,6,-1,6,1,6,6,-1,6,6,6,6]
private theorem k965_12 : ClosedSkeleton12 w965_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_13 : List Int := [-1,6,6,6,1,6,6,-1,6,6,6,6]
private theorem k965_13 : ClosedSkeleton12 w965_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w965_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w965_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w965_13 28 (by decide +kernel))
private def w965_14 : List Int := [-6,-1,-1,-1,6,6,6,-1,6,6,6,6]
private theorem k965_14 : ClosedSkeleton12 w965_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_15 : List Int := [-6,1,1,1,6,6,6,-1,6,6,6,6]
private theorem k965_15 : ClosedSkeleton12 w965_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w965_16 : List Int := [1,1,-6,1,6,6,6,-1,6,6,6,6]
private theorem k965_16 : ClosedSkeleton12 w965_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket965 : List (List Int) := [w965_0,w965_1,w965_2,w965_3,w965_4,w965_5,w965_6,w965_7,w965_8,w965_9,w965_10,w965_11,w965_12,w965_13,w965_14,w965_15,w965_16]
private theorem cov965 : dfaShardWords suffix965 6 = bucket965 := by decide +kernel
theorem close965 (v : List Int) (hv : v ∈ dfaShardWords suffix965 6) : ClosedSkeleton12 v := by
  rw [cov965] at hv
  simp only [bucket965,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k965_0
  · exact hv.symm ▸ k965_1
  · exact hv.symm ▸ k965_2
  · exact hv.symm ▸ k965_3
  · exact hv.symm ▸ k965_4
  · exact hv.symm ▸ k965_5
  · exact hv.symm ▸ k965_6
  · exact hv.symm ▸ k965_7
  · exact hv.symm ▸ k965_8
  · exact hv.symm ▸ k965_9
  · exact hv.symm ▸ k965_10
  · exact hv.symm ▸ k965_11
  · exact hv.symm ▸ k965_12
  · exact hv.symm ▸ k965_13
  · exact hv.symm ▸ k965_14
  · exact hv.symm ▸ k965_15
  · exact hv.symm ▸ k965_16
#print axioms close965
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix966 : List Int := [1,1,6,6,6,6]
private def w966_0 : List Int := [-1,-6,1,1,1,1,1,1,6,6,6,6]
private theorem k966_0 : ClosedSkeleton12 w966_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w966_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_0 28 (by decide +kernel))
private def w966_1 : List Int := [-6,-6,-6,-1,-6,1,1,1,6,6,6,6]
private theorem k966_1 : ClosedSkeleton12 w966_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_2 : List Int := [6,6,6,-1,-6,1,1,1,6,6,6,6]
private theorem k966_2 : ClosedSkeleton12 w966_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_3 : List Int := [-6,-1,-6,-6,-6,1,1,1,6,6,6,6]
private theorem k966_3 : ClosedSkeleton12 w966_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_4 : List Int := [-6,-1,6,6,6,1,1,1,6,6,6,6]
private theorem k966_4 : ClosedSkeleton12 w966_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_5 : List Int := [-6,1,1,6,1,-6,1,1,6,6,6,6]
private theorem k966_5 : ClosedSkeleton12 w966_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_6 : List Int := [6,-1,-6,1,-6,-6,1,1,6,6,6,6]
private theorem k966_6 : ClosedSkeleton12 w966_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_7 : List Int := [6,-1,6,1,-6,-6,1,1,6,6,6,6]
private theorem k966_7 : ClosedSkeleton12 w966_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_8 : List Int := [-6,-6,-1,-1,-1,6,1,1,6,6,6,6]
private theorem k966_8 : ClosedSkeleton12 w966_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w966_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_8 28 (by decide +kernel))
private def w966_9 : List Int := [-6,-6,1,1,1,6,1,1,6,6,6,6]
private theorem k966_9 : ClosedSkeleton12 w966_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_10 : List Int := [6,1,1,-6,1,6,1,1,6,6,6,6]
private theorem k966_10 : ClosedSkeleton12 w966_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w966_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_10 28 (by decide +kernel))
private def w966_11 : List Int := [6,1,1,6,1,6,1,1,6,6,6,6]
private theorem k966_11 : ClosedSkeleton12 w966_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_12 : List Int := [-6,-1,6,1,6,6,1,1,6,6,6,6]
private theorem k966_12 : ClosedSkeleton12 w966_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket966 : List (List Int) := [w966_0,w966_1,w966_2,w966_3,w966_4,w966_5,w966_6,w966_7,w966_8,w966_9,w966_10,w966_11,w966_12]
private theorem cov966 : dfaShardWords suffix966 6 = bucket966 := by decide +kernel
theorem close966 (v : List Int) (hv : v ∈ dfaShardWords suffix966 6) : ClosedSkeleton12 v := by
  rw [cov966] at hv
  simp only [bucket966,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k966_0
  · exact hv.symm ▸ k966_1
  · exact hv.symm ▸ k966_2
  · exact hv.symm ▸ k966_3
  · exact hv.symm ▸ k966_4
  · exact hv.symm ▸ k966_5
  · exact hv.symm ▸ k966_6
  · exact hv.symm ▸ k966_7
  · exact hv.symm ▸ k966_8
  · exact hv.symm ▸ k966_9
  · exact hv.symm ▸ k966_10
  · exact hv.symm ▸ k966_11
  · exact hv.symm ▸ k966_12
#print axioms close966
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix967 : List Int := [-6,1,6,6,6,6]
private def w967_0 : List Int := [-6,1,-6,-6,-1,-1,-6,1,6,6,6,6]
private theorem k967_0 : ClosedSkeleton12 w967_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_1 : List Int := [-1,-6,-1,6,-1,-1,-6,1,6,6,6,6]
private theorem k967_1 : ClosedSkeleton12 w967_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,1,6,6,6,6]
private theorem k967_2 : ClosedSkeleton12 w967_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_3 : List Int := [6,6,-1,-1,6,-1,-6,1,6,6,6,6]
private theorem k967_3 : ClosedSkeleton12 w967_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_4 : List Int := [-1,6,6,-1,6,-1,-6,1,6,6,6,6]
private theorem k967_4 : ClosedSkeleton12 w967_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_5 : List Int := [-6,1,-6,-6,1,1,-6,1,6,6,6,6]
private theorem k967_5 : ClosedSkeleton12 w967_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w967_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_5 28 (by decide +kernel))
private def w967_6 : List Int := [-1,-6,-1,6,1,1,-6,1,6,6,6,6]
private theorem k967_6 : ClosedSkeleton12 w967_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_7 : List Int := [-6,-1,-1,-6,-6,1,-6,1,6,6,6,6]
private theorem k967_7 : ClosedSkeleton12 w967_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_8 : List Int := [6,6,-1,-1,6,1,-6,1,6,6,6,6]
private theorem k967_8 : ClosedSkeleton12 w967_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_9 : List Int := [-1,6,6,-1,6,1,-6,1,6,6,6,6]
private theorem k967_9 : ClosedSkeleton12 w967_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w967_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_9 28 (by decide +kernel))
private def w967_10 : List Int := [-6,-6,1,-6,-1,-6,-6,1,6,6,6,6]
private theorem k967_10 : ClosedSkeleton12 w967_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_11 : List Int := [6,1,-6,1,1,-6,-6,1,6,6,6,6]
private theorem k967_11 : ClosedSkeleton12 w967_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_12 : List Int := [1,1,-6,-1,-6,-6,-6,1,6,6,6,6]
private theorem k967_12 : ClosedSkeleton12 w967_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w967_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 28 (by decide +kernel))
def bucket967 : List (List Int) := [w967_0,w967_1,w967_2,w967_3,w967_4,w967_5,w967_6,w967_7,w967_8,w967_9,w967_10,w967_11,w967_12]
private theorem cov967 : dfaShardWords suffix967 6 = bucket967 := by decide +kernel
theorem close967 (v : List Int) (hv : v ∈ dfaShardWords suffix967 6) : ClosedSkeleton12 v := by
  rw [cov967] at hv
  simp only [bucket967,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k967_0
  · exact hv.symm ▸ k967_1
  · exact hv.symm ▸ k967_2
  · exact hv.symm ▸ k967_3
  · exact hv.symm ▸ k967_4
  · exact hv.symm ▸ k967_5
  · exact hv.symm ▸ k967_6
  · exact hv.symm ▸ k967_7
  · exact hv.symm ▸ k967_8
  · exact hv.symm ▸ k967_9
  · exact hv.symm ▸ k967_10
  · exact hv.symm ▸ k967_11
  · exact hv.symm ▸ k967_12
#print axioms close967
end AK3.Cost13.Batch
