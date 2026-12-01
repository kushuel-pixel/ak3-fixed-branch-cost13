import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix127 : List Int := [-6,-1,6,1,-6,-1]
private def w127_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-1,6,1,-6,-1]
private theorem k127_0 : ClosedSkeleton12 w127_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w127_1 : List Int := [-6,1,6,6,6,-1,-6,-1,6,1,-6,-1]
private theorem k127_1 : ClosedSkeleton12 w127_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_1 28 (by decide +kernel))
private def w127_2 : List Int := [-1,-6,1,1,1,1,-6,-1,6,1,-6,-1]
private theorem k127_2 : ClosedSkeleton12 w127_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w127_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-1,6,1,-6,-1]
private theorem k127_3 : ClosedSkeleton12 w127_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_3 28 (by decide +kernel))
private def w127_4 : List Int := [6,6,6,-1,-6,1,-6,-1,6,1,-6,-1]
private theorem k127_4 : ClosedSkeleton12 w127_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_4 28 (by decide +kernel))
private def w127_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-1,6,1,-6,-1]
private theorem k127_5 : ClosedSkeleton12 w127_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w127_6 : List Int := [-6,-1,6,6,6,1,-6,-1,6,1,-6,-1]
private theorem k127_6 : ClosedSkeleton12 w127_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 28 (by decide +kernel))
private def w127_7 : List Int := [-6,1,1,6,1,-6,-6,-1,6,1,-6,-1]
private theorem k127_7 : ClosedSkeleton12 w127_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 28 (by decide +kernel))
private def w127_8 : List Int := [6,-1,-6,1,-6,-6,-6,-1,6,1,-6,-1]
private theorem k127_8 : ClosedSkeleton12 w127_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_8 28 (by decide +kernel))
private def w127_9 : List Int := [6,-1,6,1,-6,-6,-6,-1,6,1,-6,-1]
private theorem k127_9 : ClosedSkeleton12 w127_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 28 (by decide +kernel))
def bucket127 : List (List Int) := [w127_0,w127_1,w127_2,w127_3,w127_4,w127_5,w127_6,w127_7,w127_8,w127_9]
private theorem cov127 : dfaShardWords suffix127 6 = bucket127 := by decide +kernel
theorem close127 (v : List Int) (hv : v ∈ dfaShardWords suffix127 6) : ClosedSkeleton12 v := by
  rw [cov127] at hv
  simp only [bucket127,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k127_0
  · exact hv.symm ▸ k127_1
  · exact hv.symm ▸ k127_2
  · exact hv.symm ▸ k127_3
  · exact hv.symm ▸ k127_4
  · exact hv.symm ▸ k127_5
  · exact hv.symm ▸ k127_6
  · exact hv.symm ▸ k127_7
  · exact hv.symm ▸ k127_8
  · exact hv.symm ▸ k127_9
#print axioms close127
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix128 : List Int := [6,-1,6,1,-6,-1]
private def w128_0 : List Int := [-1,-6,-6,-6,-1,-1,6,-1,6,1,-6,-1]
private theorem k128_0 : ClosedSkeleton12 w128_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_0 28 (by decide +kernel))
private def w128_1 : List Int := [6,6,-1,6,-1,-1,6,-1,6,1,-6,-1]
private theorem k128_1 : ClosedSkeleton12 w128_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_2 : List Int := [-1,6,6,6,-1,-1,6,-1,6,1,-6,-1]
private theorem k128_2 : ClosedSkeleton12 w128_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 28 (by decide +kernel))
private def w128_3 : List Int := [1,-6,-1,-6,-6,-1,6,-1,6,1,-6,-1]
private theorem k128_3 : ClosedSkeleton12 w128_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_4 : List Int := [1,-6,1,-6,-6,-1,6,-1,6,1,-6,-1]
private theorem k128_4 : ClosedSkeleton12 w128_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_5 : List Int := [-1,-1,-6,-1,6,-1,6,-1,6,1,-6,-1]
private theorem k128_5 : ClosedSkeleton12 w128_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_6 : List Int := [-1,-1,-6,1,6,-1,6,-1,6,1,-6,-1]
private theorem k128_6 : ClosedSkeleton12 w128_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_7 : List Int := [1,-6,-6,-6,1,1,6,-1,6,1,-6,-1]
private theorem k128_7 : ClosedSkeleton12 w128_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_7 28 (by decide +kernel))
private def w128_8 : List Int := [1,6,6,6,1,1,6,-1,6,1,-6,-1]
private theorem k128_8 : ClosedSkeleton12 w128_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_9 : List Int := [6,6,-1,-1,-1,6,6,-1,6,1,-6,-1]
private theorem k128_9 : ClosedSkeleton12 w128_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_10 : List Int := [-1,6,6,-1,-1,6,6,-1,6,1,-6,-1]
private theorem k128_10 : ClosedSkeleton12 w128_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_10 28 (by decide +kernel))
private def w128_11 : List Int := [6,6,1,1,1,6,6,-1,6,1,-6,-1]
private theorem k128_11 : ClosedSkeleton12 w128_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_12 : List Int := [1,1,6,6,1,6,6,-1,6,1,-6,-1]
private theorem k128_12 : ClosedSkeleton12 w128_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_13 : List Int := [6,-1,-6,1,6,6,6,-1,6,1,-6,-1]
private theorem k128_13 : ClosedSkeleton12 w128_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_14 : List Int := [6,-1,6,1,6,6,6,-1,6,1,-6,-1]
private theorem k128_14 : ClosedSkeleton12 w128_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 28 (by decide +kernel))
private def w128_15 : List Int := [-1,-1,-1,6,6,6,6,-1,6,1,-6,-1]
private theorem k128_15 : ClosedSkeleton12 w128_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_16 : List Int := [1,1,1,6,6,6,6,-1,6,1,-6,-1]
private theorem k128_16 : ClosedSkeleton12 w128_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket128 : List (List Int) := [w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8,w128_9,w128_10,w128_11,w128_12,w128_13,w128_14,w128_15,w128_16]
private theorem cov128 : dfaShardWords suffix128 6 = bucket128 := by decide +kernel
theorem close128 (v : List Int) (hv : v ∈ dfaShardWords suffix128 6) : ClosedSkeleton12 v := by
  rw [cov128] at hv
  simp only [bucket128,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k128_0
  · exact hv.symm ▸ k128_1
  · exact hv.symm ▸ k128_2
  · exact hv.symm ▸ k128_3
  · exact hv.symm ▸ k128_4
  · exact hv.symm ▸ k128_5
  · exact hv.symm ▸ k128_6
  · exact hv.symm ▸ k128_7
  · exact hv.symm ▸ k128_8
  · exact hv.symm ▸ k128_9
  · exact hv.symm ▸ k128_10
  · exact hv.symm ▸ k128_11
  · exact hv.symm ▸ k128_12
  · exact hv.symm ▸ k128_13
  · exact hv.symm ▸ k128_14
  · exact hv.symm ▸ k128_15
  · exact hv.symm ▸ k128_16
#print axioms close128
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix129 : List Int := [1,1,6,1,-6,-1]
private def w129_0 : List Int := [-6,-6,-1,-6,-6,1,1,1,6,1,-6,-1]
private theorem k129_0 : ClosedSkeleton12 w129_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w129_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w129_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_0 28 (by decide +kernel))
private def w129_1 : List Int := [-6,-6,-1,6,6,1,1,1,6,1,-6,-1]
private theorem k129_1 : ClosedSkeleton12 w129_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_2 : List Int := [1,1,-6,-1,-1,-6,1,1,6,1,-6,-1]
private theorem k129_2 : ClosedSkeleton12 w129_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_3 : List Int := [1,-6,-1,6,-1,6,1,1,6,1,-6,-1]
private theorem k129_3 : ClosedSkeleton12 w129_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_4 : List Int := [1,-6,1,6,-1,6,1,1,6,1,-6,-1]
private theorem k129_4 : ClosedSkeleton12 w129_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_5 : List Int := [-6,-1,-6,-6,1,6,1,1,6,1,-6,-1]
private theorem k129_5 : ClosedSkeleton12 w129_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w129_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w129_5 28 (by decide +kernel))
private def w129_6 : List Int := [-1,6,6,1,6,6,1,1,6,1,-6,-1]
private theorem k129_6 : ClosedSkeleton12 w129_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket129 : List (List Int) := [w129_0,w129_1,w129_2,w129_3,w129_4,w129_5,w129_6]
private theorem cov129 : dfaShardWords suffix129 6 = bucket129 := by decide +kernel
theorem close129 (v : List Int) (hv : v ∈ dfaShardWords suffix129 6) : ClosedSkeleton12 v := by
  rw [cov129] at hv
  simp only [bucket129,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k129_0
  · exact hv.symm ▸ k129_1
  · exact hv.symm ▸ k129_2
  · exact hv.symm ▸ k129_3
  · exact hv.symm ▸ k129_4
  · exact hv.symm ▸ k129_5
  · exact hv.symm ▸ k129_6
#print axioms close129
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix130 : List Int := [-6,1,6,1,-6,-1]
private def w130_0 : List Int := [6,1,6,-1,-1,-1,-6,1,6,1,-6,-1]
private theorem k130_0 : ClosedSkeleton12 w130_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_1 : List Int := [-1,6,-1,-6,-6,-1,-6,1,6,1,-6,-1]
private theorem k130_1 : ClosedSkeleton12 w130_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_2 : List Int := [1,1,6,-1,6,-1,-6,1,6,1,-6,-1]
private theorem k130_2 : ClosedSkeleton12 w130_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_3 : List Int := [1,6,1,1,1,1,-6,1,6,1,-6,-1]
private theorem k130_3 : ClosedSkeleton12 w130_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_4 : List Int := [6,1,6,1,1,1,-6,1,6,1,-6,-1]
private theorem k130_4 : ClosedSkeleton12 w130_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_5 : List Int := [-1,-1,-6,-1,-6,1,-6,1,6,1,-6,-1]
private theorem k130_5 : ClosedSkeleton12 w130_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_5 28 (by decide +kernel))
private def w130_6 : List Int := [-1,-1,-6,1,-6,1,-6,1,6,1,-6,-1]
private theorem k130_6 : ClosedSkeleton12 w130_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_7 : List Int := [-6,-6,-6,1,6,1,-6,1,6,1,-6,-1]
private theorem k130_7 : ClosedSkeleton12 w130_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_8 : List Int := [6,6,6,1,6,1,-6,1,6,1,-6,-1]
private theorem k130_8 : ClosedSkeleton12 w130_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_9 : List Int := [1,-6,-1,6,6,1,-6,1,6,1,-6,-1]
private theorem k130_9 : ClosedSkeleton12 w130_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_10 : List Int := [1,-6,1,6,6,1,-6,1,6,1,-6,-1]
private theorem k130_10 : ClosedSkeleton12 w130_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_11 : List Int := [-6,-1,-1,-6,1,-6,-6,1,6,1,-6,-1]
private theorem k130_11 : ClosedSkeleton12 w130_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_12 : List Int := [6,-1,-6,-1,-6,-6,-6,1,6,1,-6,-1]
private theorem k130_12 : ClosedSkeleton12 w130_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 28 (by decide +kernel))
private def w130_13 : List Int := [6,-1,6,-1,-6,-6,-6,1,6,1,-6,-1]
private theorem k130_13 : ClosedSkeleton12 w130_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_13 28 (by decide +kernel))
def bucket130 : List (List Int) := [w130_0,w130_1,w130_2,w130_3,w130_4,w130_5,w130_6,w130_7,w130_8,w130_9,w130_10,w130_11,w130_12,w130_13]
private theorem cov130 : dfaShardWords suffix130 6 = bucket130 := by decide +kernel
theorem close130 (v : List Int) (hv : v ∈ dfaShardWords suffix130 6) : ClosedSkeleton12 v := by
  rw [cov130] at hv
  simp only [bucket130,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k130_0
  · exact hv.symm ▸ k130_1
  · exact hv.symm ▸ k130_2
  · exact hv.symm ▸ k130_3
  · exact hv.symm ▸ k130_4
  · exact hv.symm ▸ k130_5
  · exact hv.symm ▸ k130_6
  · exact hv.symm ▸ k130_7
  · exact hv.symm ▸ k130_8
  · exact hv.symm ▸ k130_9
  · exact hv.symm ▸ k130_10
  · exact hv.symm ▸ k130_11
  · exact hv.symm ▸ k130_12
  · exact hv.symm ▸ k130_13
#print axioms close130
end AK3.Cost13.Batch
