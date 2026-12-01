import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix359 : List Int := [6,6,1,1,-6,1]
private def w359_0 : List Int := [-1,-6,-1,-6,-1,-1,6,6,1,1,-6,1]
private theorem k359_0 : ClosedSkeleton12 w359_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_1 : List Int := [-6,1,6,6,-1,-1,6,6,1,1,-6,1]
private theorem k359_1 : ClosedSkeleton12 w359_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_2 : List Int := [-1,-6,-6,-1,-6,-1,6,6,1,1,-6,1]
private theorem k359_2 : ClosedSkeleton12 w359_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_3 : List Int := [1,-6,-6,-1,6,-1,6,6,1,1,-6,1]
private theorem k359_3 : ClosedSkeleton12 w359_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w359_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_3 28 (by decide +kernel))
private def w359_4 : List Int := [-1,6,-1,-6,1,1,6,6,1,1,-6,1]
private theorem k359_4 : ClosedSkeleton12 w359_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w359_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_4 28 (by decide +kernel))
private def w359_5 : List Int := [1,6,-1,6,1,1,6,6,1,1,-6,1]
private theorem k359_5 : ClosedSkeleton12 w359_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_6 : List Int := [6,6,-1,-1,-6,1,6,6,1,1,-6,1]
private theorem k359_6 : ClosedSkeleton12 w359_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w359_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 28 (by decide +kernel))
private def w359_7 : List Int := [-1,6,6,-1,-6,1,6,6,1,1,-6,1]
private theorem k359_7 : ClosedSkeleton12 w359_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_8 : List Int := [-6,-1,-1,6,6,1,6,6,1,1,-6,1]
private theorem k359_8 : ClosedSkeleton12 w359_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket359 : List (List Int) := [w359_0,w359_1,w359_2,w359_3,w359_4,w359_5,w359_6,w359_7,w359_8]
private theorem cov359 : dfaShardWords suffix359 6 = bucket359 := by decide +kernel
theorem close359 (v : List Int) (hv : v ∈ dfaShardWords suffix359 6) : ClosedSkeleton12 v := by
  rw [cov359] at hv
  simp only [bucket359,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k359_0
  · exact hv.symm ▸ k359_1
  · exact hv.symm ▸ k359_2
  · exact hv.symm ▸ k359_3
  · exact hv.symm ▸ k359_4
  · exact hv.symm ▸ k359_5
  · exact hv.symm ▸ k359_6
  · exact hv.symm ▸ k359_7
  · exact hv.symm ▸ k359_8
#print axioms close359
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix360 : List Int := [-1,-1,-6,1,-6,1]
private def w360_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,-1,-6,1,-6,1]
private theorem k360_0 : ClosedSkeleton12 w360_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,-1,-6,1,-6,1]
private theorem k360_1 : ClosedSkeleton12 w360_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_2 : List Int := [-1,6,1,1,-6,-1,-1,-1,-6,1,-6,1]
private theorem k360_2 : ClosedSkeleton12 w360_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_3 : List Int := [1,6,1,1,6,-1,-1,-1,-6,1,-6,1]
private theorem k360_3 : ClosedSkeleton12 w360_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_4 : List Int := [6,1,6,1,6,-1,-1,-1,-6,1,-6,1]
private theorem k360_4 : ClosedSkeleton12 w360_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_5 : List Int := [6,-1,-6,-6,-1,-6,-1,-1,-6,1,-6,1]
private theorem k360_5 : ClosedSkeleton12 w360_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w360_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_5 28 (by decide +kernel))
private def w360_6 : List Int := [6,-1,6,6,-1,-6,-1,-1,-6,1,-6,1]
private theorem k360_6 : ClosedSkeleton12 w360_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_6 28 (by decide +kernel))
private def w360_7 : List Int := [6,1,1,1,1,-6,-1,-1,-6,1,-6,1]
private theorem k360_7 : ClosedSkeleton12 w360_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_7 28 (by decide +kernel))
private def w360_8 : List Int := [-1,-6,1,-6,1,-6,-1,-1,-6,1,-6,1]
private theorem k360_8 : ClosedSkeleton12 w360_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_9 : List Int := [1,-6,-6,1,-6,-6,-1,-1,-6,1,-6,1]
private theorem k360_9 : ClosedSkeleton12 w360_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_10 : List Int := [-1,-1,6,-1,-1,6,-1,-1,-6,1,-6,1]
private theorem k360_10 : ClosedSkeleton12 w360_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_11 : List Int := [-1,6,-1,6,-1,6,-1,-1,-6,1,-6,1]
private theorem k360_11 : ClosedSkeleton12 w360_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_12 : List Int := [1,-6,-1,-6,1,6,-1,-1,-6,1,-6,1]
private theorem k360_12 : ClosedSkeleton12 w360_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_13 : List Int := [1,-6,1,-6,1,6,-1,-1,-6,1,-6,1]
private theorem k360_13 : ClosedSkeleton12 w360_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w360_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_13 28 (by decide +kernel))
private def w360_14 : List Int := [-6,-6,-1,-1,6,6,-1,-1,-6,1,-6,1]
private theorem k360_14 : ClosedSkeleton12 w360_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket360 : List (List Int) := [w360_0,w360_1,w360_2,w360_3,w360_4,w360_5,w360_6,w360_7,w360_8,w360_9,w360_10,w360_11,w360_12,w360_13,w360_14]
private theorem cov360 : dfaShardWords suffix360 6 = bucket360 := by decide +kernel
theorem close360 (v : List Int) (hv : v ∈ dfaShardWords suffix360 6) : ClosedSkeleton12 v := by
  rw [cov360] at hv
  simp only [bucket360,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k360_0
  · exact hv.symm ▸ k360_1
  · exact hv.symm ▸ k360_2
  · exact hv.symm ▸ k360_3
  · exact hv.symm ▸ k360_4
  · exact hv.symm ▸ k360_5
  · exact hv.symm ▸ k360_6
  · exact hv.symm ▸ k360_7
  · exact hv.symm ▸ k360_8
  · exact hv.symm ▸ k360_9
  · exact hv.symm ▸ k360_10
  · exact hv.symm ▸ k360_11
  · exact hv.symm ▸ k360_12
  · exact hv.symm ▸ k360_13
  · exact hv.symm ▸ k360_14
#print axioms close360
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix361 : List Int := [-6,-1,-6,1,-6,1]
private def w361_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,-1,-6,1,-6,1]
private theorem k361_0 : ClosedSkeleton12 w361_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w361_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 28 (by decide +kernel))
private def w361_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,-1,-6,1,-6,1]
private theorem k361_1 : ClosedSkeleton12 w361_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_2 : List Int := [1,1,1,-6,-1,-1,-6,-1,-6,1,-6,1]
private theorem k361_2 : ClosedSkeleton12 w361_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,-1,-6,1,-6,1]
private theorem k361_3 : ClosedSkeleton12 w361_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_4 : List Int := [6,6,6,-1,-6,-1,-6,-1,-6,1,-6,1]
private theorem k361_4 : ClosedSkeleton12 w361_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,-1,-6,1,-6,1]
private theorem k361_5 : ClosedSkeleton12 w361_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_6 : List Int := [-6,-1,6,6,6,-1,-6,-1,-6,1,-6,1]
private theorem k361_6 : ClosedSkeleton12 w361_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_7 : List Int := [6,-1,-1,-1,6,1,-6,-1,-6,1,-6,1]
private theorem k361_7 : ClosedSkeleton12 w361_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_8 : List Int := [6,1,1,1,6,1,-6,-1,-6,1,-6,1]
private theorem k361_8 : ClosedSkeleton12 w361_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_9 : List Int := [-6,-1,-1,6,-1,-6,-6,-1,-6,1,-6,1]
private theorem k361_9 : ClosedSkeleton12 w361_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_10 : List Int := [-6,-1,-1,6,1,-6,-6,-1,-6,1,-6,1]
private theorem k361_10 : ClosedSkeleton12 w361_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w361_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w361_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_10 28 (by decide +kernel))
private def w361_11 : List Int := [6,1,-6,-1,-6,-6,-6,-1,-6,1,-6,1]
private theorem k361_11 : ClosedSkeleton12 w361_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_12 : List Int := [6,6,1,-6,-6,-6,-6,-1,-6,1,-6,1]
private theorem k361_12 : ClosedSkeleton12 w361_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket361 : List (List Int) := [w361_0,w361_1,w361_2,w361_3,w361_4,w361_5,w361_6,w361_7,w361_8,w361_9,w361_10,w361_11,w361_12]
private theorem cov361 : dfaShardWords suffix361 6 = bucket361 := by decide +kernel
theorem close361 (v : List Int) (hv : v ∈ dfaShardWords suffix361 6) : ClosedSkeleton12 v := by
  rw [cov361] at hv
  simp only [bucket361,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k361_0
  · exact hv.symm ▸ k361_1
  · exact hv.symm ▸ k361_2
  · exact hv.symm ▸ k361_3
  · exact hv.symm ▸ k361_4
  · exact hv.symm ▸ k361_5
  · exact hv.symm ▸ k361_6
  · exact hv.symm ▸ k361_7
  · exact hv.symm ▸ k361_8
  · exact hv.symm ▸ k361_9
  · exact hv.symm ▸ k361_10
  · exact hv.symm ▸ k361_11
  · exact hv.symm ▸ k361_12
#print axioms close361
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix362 : List Int := [6,-1,-6,1,-6,1]
private def w362_0 : List Int := [-6,1,6,-1,-1,-1,6,-1,-6,1,-6,1]
private theorem k362_0 : ClosedSkeleton12 w362_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_1 : List Int := [6,6,1,6,-1,-1,6,-1,-6,1,-6,1]
private theorem k362_1 : ClosedSkeleton12 w362_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w362_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w362_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w362_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w362_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w362_1 28 (by decide +kernel))
private def w362_2 : List Int := [-1,-6,-1,-6,-6,-1,6,-1,-6,1,-6,1]
private theorem k362_2 : ClosedSkeleton12 w362_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_3 : List Int := [1,1,-6,-1,6,-1,6,-1,-6,1,-6,1]
private theorem k362_3 : ClosedSkeleton12 w362_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_4 : List Int := [-6,1,6,1,1,1,6,-1,-6,1,-6,1]
private theorem k362_4 : ClosedSkeleton12 w362_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_5 : List Int := [6,6,1,6,1,1,6,-1,-6,1,-6,1]
private theorem k362_5 : ClosedSkeleton12 w362_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_6 : List Int := [-1,-6,-1,-6,-6,1,6,-1,-6,1,-6,1]
private theorem k362_6 : ClosedSkeleton12 w362_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_7 : List Int := [1,1,-6,-1,6,1,6,-1,-6,1,-6,1]
private theorem k362_7 : ClosedSkeleton12 w362_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_8 : List Int := [1,1,6,6,-1,6,6,-1,-6,1,-6,1]
private theorem k362_8 : ClosedSkeleton12 w362_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_9 : List Int := [-1,6,6,1,1,6,6,-1,-6,1,-6,1]
private theorem k362_9 : ClosedSkeleton12 w362_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_10 : List Int := [-6,-6,-6,-6,1,6,6,-1,-6,1,-6,1]
private theorem k362_10 : ClosedSkeleton12 w362_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_11 : List Int := [6,1,-6,-1,6,6,6,-1,-6,1,-6,1]
private theorem k362_11 : ClosedSkeleton12 w362_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket362 : List (List Int) := [w362_0,w362_1,w362_2,w362_3,w362_4,w362_5,w362_6,w362_7,w362_8,w362_9,w362_10,w362_11]
private theorem cov362 : dfaShardWords suffix362 6 = bucket362 := by decide +kernel
theorem close362 (v : List Int) (hv : v ∈ dfaShardWords suffix362 6) : ClosedSkeleton12 v := by
  rw [cov362] at hv
  simp only [bucket362,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k362_0
  · exact hv.symm ▸ k362_1
  · exact hv.symm ▸ k362_2
  · exact hv.symm ▸ k362_3
  · exact hv.symm ▸ k362_4
  · exact hv.symm ▸ k362_5
  · exact hv.symm ▸ k362_6
  · exact hv.symm ▸ k362_7
  · exact hv.symm ▸ k362_8
  · exact hv.symm ▸ k362_9
  · exact hv.symm ▸ k362_10
  · exact hv.symm ▸ k362_11
#print axioms close362
end AK3.Cost13.Batch
