import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix960 : List Int := [-1,6,1,6,6,6]
private def w960_0 : List Int := [-1,-1,-6,-1,-1,-1,-1,6,1,6,6,6]
private theorem k960_0 : ClosedSkeleton12 w960_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_1 : List Int := [1,1,1,1,-6,-1,-1,6,1,6,6,6]
private theorem k960_1 : ClosedSkeleton12 w960_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_2 : List Int := [-1,-6,-6,-6,-1,-6,-1,6,1,6,6,6]
private theorem k960_2 : ClosedSkeleton12 w960_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_3 : List Int := [6,6,-1,6,-1,-6,-1,6,1,6,6,6]
private theorem k960_3 : ClosedSkeleton12 w960_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w960_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_3 28 (by decide +kernel))
private def w960_4 : List Int := [-1,6,6,6,-1,-6,-1,6,1,6,6,6]
private theorem k960_4 : ClosedSkeleton12 w960_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 28 (by decide +kernel))
private def w960_5 : List Int := [-6,-1,6,1,1,-6,-1,6,1,6,6,6]
private theorem k960_5 : ClosedSkeleton12 w960_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_6 : List Int := [1,-6,-1,-6,-6,-6,-1,6,1,6,6,6]
private theorem k960_6 : ClosedSkeleton12 w960_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_7 : List Int := [1,-6,1,-6,-6,-6,-1,6,1,6,6,6]
private theorem k960_7 : ClosedSkeleton12 w960_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_8 : List Int := [1,6,-1,-1,-1,6,-1,6,1,6,6,6]
private theorem k960_8 : ClosedSkeleton12 w960_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_9 : List Int := [-6,-6,1,6,-1,6,-1,6,1,6,6,6]
private theorem k960_9 : ClosedSkeleton12 w960_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w960_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 28 (by decide +kernel))
private def w960_10 : List Int := [1,6,1,1,1,6,-1,6,1,6,6,6]
private theorem k960_10 : ClosedSkeleton12 w960_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_11 : List Int := [6,1,6,1,1,6,-1,6,1,6,6,6]
private theorem k960_11 : ClosedSkeleton12 w960_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_12 : List Int := [-6,-6,-6,1,6,6,-1,6,1,6,6,6]
private theorem k960_12 : ClosedSkeleton12 w960_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_13 : List Int := [6,6,6,1,6,6,-1,6,1,6,6,6]
private theorem k960_13 : ClosedSkeleton12 w960_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_14 : List Int := [1,-6,-1,6,6,6,-1,6,1,6,6,6]
private theorem k960_14 : ClosedSkeleton12 w960_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_15 : List Int := [1,-6,1,6,6,6,-1,6,1,6,6,6]
private theorem k960_15 : ClosedSkeleton12 w960_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket960 : List (List Int) := [w960_0,w960_1,w960_2,w960_3,w960_4,w960_5,w960_6,w960_7,w960_8,w960_9,w960_10,w960_11,w960_12,w960_13,w960_14,w960_15]
private theorem cov960 : dfaShardWords suffix960 6 = bucket960 := by decide +kernel
theorem close960 (v : List Int) (hv : v ∈ dfaShardWords suffix960 6) : ClosedSkeleton12 v := by
  rw [cov960] at hv
  simp only [bucket960,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k960_0
  · exact hv.symm ▸ k960_1
  · exact hv.symm ▸ k960_2
  · exact hv.symm ▸ k960_3
  · exact hv.symm ▸ k960_4
  · exact hv.symm ▸ k960_5
  · exact hv.symm ▸ k960_6
  · exact hv.symm ▸ k960_7
  · exact hv.symm ▸ k960_8
  · exact hv.symm ▸ k960_9
  · exact hv.symm ▸ k960_10
  · exact hv.symm ▸ k960_11
  · exact hv.symm ▸ k960_12
  · exact hv.symm ▸ k960_13
  · exact hv.symm ▸ k960_14
  · exact hv.symm ▸ k960_15
#print axioms close960
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix961 : List Int := [1,6,1,6,6,6]
private def w961_0 : List Int := [-1,-1,-6,1,1,1,1,6,1,6,6,6]
private theorem k961_0 : ClosedSkeleton12 w961_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_1 : List Int := [1,1,1,1,-6,1,1,6,1,6,6,6]
private theorem k961_1 : ClosedSkeleton12 w961_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_1 28 (by decide +kernel))
private def w961_2 : List Int := [-1,-6,-6,-6,-1,-6,1,6,1,6,6,6]
private theorem k961_2 : ClosedSkeleton12 w961_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_2 28 (by decide +kernel))
private def w961_3 : List Int := [6,6,-1,6,-1,-6,1,6,1,6,6,6]
private theorem k961_3 : ClosedSkeleton12 w961_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_4 : List Int := [-1,6,6,6,-1,-6,1,6,1,6,6,6]
private theorem k961_4 : ClosedSkeleton12 w961_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_5 : List Int := [-6,-1,6,1,1,-6,1,6,1,6,6,6]
private theorem k961_5 : ClosedSkeleton12 w961_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_6 : List Int := [1,-6,-1,-6,-6,-6,1,6,1,6,6,6]
private theorem k961_6 : ClosedSkeleton12 w961_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_7 : List Int := [1,-6,1,-6,-6,-6,1,6,1,6,6,6]
private theorem k961_7 : ClosedSkeleton12 w961_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_7 28 (by decide +kernel))
private def w961_8 : List Int := [1,6,-1,-1,-1,6,1,6,1,6,6,6]
private theorem k961_8 : ClosedSkeleton12 w961_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_9 : List Int := [-6,-6,1,6,-1,6,1,6,1,6,6,6]
private theorem k961_9 : ClosedSkeleton12 w961_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_10 : List Int := [1,6,1,1,1,6,1,6,1,6,6,6]
private theorem k961_10 : ClosedSkeleton12 w961_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_11 : List Int := [6,1,6,1,1,6,1,6,1,6,6,6]
private theorem k961_11 : ClosedSkeleton12 w961_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_12 : List Int := [-6,-6,-6,1,6,6,1,6,1,6,6,6]
private theorem k961_12 : ClosedSkeleton12 w961_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_13 : List Int := [6,6,6,1,6,6,1,6,1,6,6,6]
private theorem k961_13 : ClosedSkeleton12 w961_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w961_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w961_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w961_13 28 (by decide +kernel))
private def w961_14 : List Int := [1,-6,-1,6,6,6,1,6,1,6,6,6]
private theorem k961_14 : ClosedSkeleton12 w961_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w961_15 : List Int := [1,-6,1,6,6,6,1,6,1,6,6,6]
private theorem k961_15 : ClosedSkeleton12 w961_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket961 : List (List Int) := [w961_0,w961_1,w961_2,w961_3,w961_4,w961_5,w961_6,w961_7,w961_8,w961_9,w961_10,w961_11,w961_12,w961_13,w961_14,w961_15]
private theorem cov961 : dfaShardWords suffix961 6 = bucket961 := by decide +kernel
theorem close961 (v : List Int) (hv : v ∈ dfaShardWords suffix961 6) : ClosedSkeleton12 v := by
  rw [cov961] at hv
  simp only [bucket961,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k961_0
  · exact hv.symm ▸ k961_1
  · exact hv.symm ▸ k961_2
  · exact hv.symm ▸ k961_3
  · exact hv.symm ▸ k961_4
  · exact hv.symm ▸ k961_5
  · exact hv.symm ▸ k961_6
  · exact hv.symm ▸ k961_7
  · exact hv.symm ▸ k961_8
  · exact hv.symm ▸ k961_9
  · exact hv.symm ▸ k961_10
  · exact hv.symm ▸ k961_11
  · exact hv.symm ▸ k961_12
  · exact hv.symm ▸ k961_13
  · exact hv.symm ▸ k961_14
  · exact hv.symm ▸ k961_15
#print axioms close961
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix962 : List Int := [6,6,1,6,6,6]
private def w962_0 : List Int := [1,-6,-6,-1,-1,-1,6,6,1,6,6,6]
private theorem k962_0 : ClosedSkeleton12 w962_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w962_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_0 28 (by decide +kernel))
private def w962_1 : List Int := [-6,1,-6,1,-6,-1,6,6,1,6,6,6]
private theorem k962_1 : ClosedSkeleton12 w962_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_2 : List Int := [-6,-6,1,-6,-6,-1,6,6,1,6,6,6]
private theorem k962_2 : ClosedSkeleton12 w962_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w962_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_2 28 (by decide +kernel))
private def w962_3 : List Int := [6,-1,-6,-1,6,-1,6,6,1,6,6,6]
private theorem k962_3 : ClosedSkeleton12 w962_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_4 : List Int := [6,-1,6,-1,6,-1,6,6,1,6,6,6]
private theorem k962_4 : ClosedSkeleton12 w962_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_5 : List Int := [1,-6,-6,1,1,1,6,6,1,6,6,6]
private theorem k962_5 : ClosedSkeleton12 w962_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_6 : List Int := [6,-1,-1,6,1,1,6,6,1,6,6,6]
private theorem k962_6 : ClosedSkeleton12 w962_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_7 : List Int := [-6,1,-6,-1,-6,1,6,6,1,6,6,6]
private theorem k962_7 : ClosedSkeleton12 w962_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_8 : List Int := [6,1,-6,1,-6,1,6,6,1,6,6,6]
private theorem k962_8 : ClosedSkeleton12 w962_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_9 : List Int := [-6,-1,-6,-1,6,1,6,6,1,6,6,6]
private theorem k962_9 : ClosedSkeleton12 w962_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_10 : List Int := [-1,6,1,1,6,1,6,6,1,6,6,6]
private theorem k962_10 : ClosedSkeleton12 w962_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_11 : List Int := [-6,-6,-6,-1,-1,6,6,6,1,6,6,6]
private theorem k962_11 : ClosedSkeleton12 w962_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w962_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_11 28 (by decide +kernel))
private def w962_12 : List Int := [6,6,6,-1,-1,6,6,6,1,6,6,6]
private theorem k962_12 : ClosedSkeleton12 w962_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_13 : List Int := [-6,-1,-6,-6,-1,6,6,6,1,6,6,6]
private theorem k962_13 : ClosedSkeleton12 w962_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_14 : List Int := [-1,-6,1,6,1,6,6,6,1,6,6,6]
private theorem k962_14 : ClosedSkeleton12 w962_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_15 : List Int := [1,6,6,-1,6,6,6,6,1,6,6,6]
private theorem k962_15 : ClosedSkeleton12 w962_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_16 : List Int := [1,6,6,1,6,6,6,6,1,6,6,6]
private theorem k962_16 : ClosedSkeleton12 w962_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_17 : List Int := [-1,-1,6,6,6,6,6,6,1,6,6,6]
private theorem k962_17 : ClosedSkeleton12 w962_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket962 : List (List Int) := [w962_0,w962_1,w962_2,w962_3,w962_4,w962_5,w962_6,w962_7,w962_8,w962_9,w962_10,w962_11,w962_12,w962_13,w962_14,w962_15,w962_16,w962_17]
private theorem cov962 : dfaShardWords suffix962 6 = bucket962 := by decide +kernel
theorem close962 (v : List Int) (hv : v ∈ dfaShardWords suffix962 6) : ClosedSkeleton12 v := by
  rw [cov962] at hv
  simp only [bucket962,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k962_0
  · exact hv.symm ▸ k962_1
  · exact hv.symm ▸ k962_2
  · exact hv.symm ▸ k962_3
  · exact hv.symm ▸ k962_4
  · exact hv.symm ▸ k962_5
  · exact hv.symm ▸ k962_6
  · exact hv.symm ▸ k962_7
  · exact hv.symm ▸ k962_8
  · exact hv.symm ▸ k962_9
  · exact hv.symm ▸ k962_10
  · exact hv.symm ▸ k962_11
  · exact hv.symm ▸ k962_12
  · exact hv.symm ▸ k962_13
  · exact hv.symm ▸ k962_14
  · exact hv.symm ▸ k962_15
  · exact hv.symm ▸ k962_16
  · exact hv.symm ▸ k962_17
#print axioms close962
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix963 : List Int := [-1,-1,6,6,6,6]
private def w963_0 : List Int := [-1,-6,-1,-1,-1,-1,-1,-1,6,6,6,6]
private theorem k963_0 : ClosedSkeleton12 w963_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 28 (by decide +kernel))
private def w963_1 : List Int := [-1,-1,-1,-6,-1,-1,-1,-1,6,6,6,6]
private theorem k963_1 : ClosedSkeleton12 w963_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_1 28 (by decide +kernel))
private def w963_2 : List Int := [1,1,1,-6,-1,-1,-1,-1,6,6,6,6]
private theorem k963_2 : ClosedSkeleton12 w963_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_3 : List Int := [-6,-6,-6,-1,-6,-1,-1,-1,6,6,6,6]
private theorem k963_3 : ClosedSkeleton12 w963_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_4 : List Int := [6,6,6,-1,-6,-1,-1,-1,6,6,6,6]
private theorem k963_4 : ClosedSkeleton12 w963_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_5 : List Int := [-6,-1,-6,-6,-6,-1,-1,-1,6,6,6,6]
private theorem k963_5 : ClosedSkeleton12 w963_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_6 : List Int := [-6,-1,6,6,6,-1,-1,-1,6,6,6,6]
private theorem k963_6 : ClosedSkeleton12 w963_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_7 : List Int := [-6,-1,-1,6,-1,-6,-1,-1,6,6,6,6]
private theorem k963_7 : ClosedSkeleton12 w963_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_8 : List Int := [-6,-1,-1,6,1,-6,-1,-1,6,6,6,6]
private theorem k963_8 : ClosedSkeleton12 w963_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_8 28 (by decide +kernel))
private def w963_9 : List Int := [6,1,-6,-1,-6,-6,-1,-1,6,6,6,6]
private theorem k963_9 : ClosedSkeleton12 w963_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_9 28 (by decide +kernel))
private def w963_10 : List Int := [6,6,1,-6,-6,-6,-1,-1,6,6,6,6]
private theorem k963_10 : ClosedSkeleton12 w963_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_11 : List Int := [6,-1,-1,-6,-1,6,-1,-1,6,6,6,6]
private theorem k963_11 : ClosedSkeleton12 w963_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_12 : List Int := [-6,1,6,-1,6,6,-1,-1,6,6,6,6]
private theorem k963_12 : ClosedSkeleton12 w963_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_13 : List Int := [-6,1,6,1,6,6,-1,-1,6,6,6,6]
private theorem k963_13 : ClosedSkeleton12 w963_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 28 (by decide +kernel))
private def w963_14 : List Int := [6,6,1,6,6,6,-1,-1,6,6,6,6]
private theorem k963_14 : ClosedSkeleton12 w963_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket963 : List (List Int) := [w963_0,w963_1,w963_2,w963_3,w963_4,w963_5,w963_6,w963_7,w963_8,w963_9,w963_10,w963_11,w963_12,w963_13,w963_14]
private theorem cov963 : dfaShardWords suffix963 6 = bucket963 := by decide +kernel
theorem close963 (v : List Int) (hv : v ∈ dfaShardWords suffix963 6) : ClosedSkeleton12 v := by
  rw [cov963] at hv
  simp only [bucket963,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k963_0
  · exact hv.symm ▸ k963_1
  · exact hv.symm ▸ k963_2
  · exact hv.symm ▸ k963_3
  · exact hv.symm ▸ k963_4
  · exact hv.symm ▸ k963_5
  · exact hv.symm ▸ k963_6
  · exact hv.symm ▸ k963_7
  · exact hv.symm ▸ k963_8
  · exact hv.symm ▸ k963_9
  · exact hv.symm ▸ k963_10
  · exact hv.symm ▸ k963_11
  · exact hv.symm ▸ k963_12
  · exact hv.symm ▸ k963_13
  · exact hv.symm ▸ k963_14
#print axioms close963
end AK3.Cost13.Batch
