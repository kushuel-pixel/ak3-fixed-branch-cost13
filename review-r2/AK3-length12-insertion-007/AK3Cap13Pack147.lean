import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix591 : List Int := [-1,6,6,1,1,-6]
private def w591_0 : List Int := [6,6,-1,6,6,-1,-1,6,6,1,1,-6]
private theorem k591_0 : ClosedSkeleton12 w591_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_1 : List Int := [-1,6,6,6,6,-1,-1,6,6,1,1,-6]
private theorem k591_1 : ClosedSkeleton12 w591_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w591_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 28 (by decide +kernel))
private def w591_2 : List Int := [1,-6,-1,-6,-1,-6,-1,6,6,1,1,-6]
private theorem k591_2 : ClosedSkeleton12 w591_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_3 : List Int := [1,-6,1,-6,-1,-6,-1,6,6,1,1,-6]
private theorem k591_3 : ClosedSkeleton12 w591_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_4 : List Int := [-1,-1,6,1,1,-6,-1,6,6,1,1,-6]
private theorem k591_4 : ClosedSkeleton12 w591_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_5 : List Int := [6,1,-6,-6,1,-6,-1,6,6,1,1,-6]
private theorem k591_5 : ClosedSkeleton12 w591_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_6 : List Int := [-1,-6,-1,-6,-1,6,-1,6,6,1,1,-6]
private theorem k591_6 : ClosedSkeleton12 w591_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_7 : List Int := [-6,1,6,6,-1,6,-1,6,6,1,1,-6]
private theorem k591_7 : ClosedSkeleton12 w591_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_8 : List Int := [1,6,1,6,1,6,-1,6,6,1,1,-6]
private theorem k591_8 : ClosedSkeleton12 w591_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_9 : List Int := [6,1,6,6,1,6,-1,6,6,1,1,-6]
private theorem k591_9 : ClosedSkeleton12 w591_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_10 : List Int := [1,-6,-6,-1,6,6,-1,6,6,1,1,-6]
private theorem k591_10 : ClosedSkeleton12 w591_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket591 : List (List Int) := [w591_0,w591_1,w591_2,w591_3,w591_4,w591_5,w591_6,w591_7,w591_8,w591_9,w591_10]
private theorem cov591 : dfaShardWords suffix591 6 = bucket591 := by decide +kernel
theorem close591 (v : List Int) (hv : v ∈ dfaShardWords suffix591 6) : ClosedSkeleton12 v := by
  rw [cov591] at hv
  simp only [bucket591,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k591_0
  · exact hv.symm ▸ k591_1
  · exact hv.symm ▸ k591_2
  · exact hv.symm ▸ k591_3
  · exact hv.symm ▸ k591_4
  · exact hv.symm ▸ k591_5
  · exact hv.symm ▸ k591_6
  · exact hv.symm ▸ k591_7
  · exact hv.symm ▸ k591_8
  · exact hv.symm ▸ k591_9
  · exact hv.symm ▸ k591_10
#print axioms close591
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix592 : List Int := [1,6,6,1,1,-6]
private def w592_0 : List Int := [-1,-6,-6,1,1,1,1,6,6,1,1,-6]
private theorem k592_0 : ClosedSkeleton12 w592_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_1 : List Int := [1,6,1,1,-6,1,1,6,6,1,1,-6]
private theorem k592_1 : ClosedSkeleton12 w592_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_2 : List Int := [6,1,6,1,-6,1,1,6,6,1,1,-6]
private theorem k592_2 : ClosedSkeleton12 w592_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_3 : List Int := [-6,1,-6,-1,6,1,1,6,6,1,1,-6]
private theorem k592_3 : ClosedSkeleton12 w592_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_4 : List Int := [6,1,-6,1,6,1,1,6,6,1,1,-6]
private theorem k592_4 : ClosedSkeleton12 w592_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w592_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_4 28 (by decide +kernel))
private def w592_5 : List Int := [-6,-1,-1,-1,-1,-6,1,6,6,1,1,-6]
private theorem k592_5 : ClosedSkeleton12 w592_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_6 : List Int := [-1,-1,-1,-1,-6,-6,1,6,6,1,1,-6]
private theorem k592_6 : ClosedSkeleton12 w592_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_7 : List Int := [-1,-6,1,6,-1,6,1,6,6,1,1,-6]
private theorem k592_7 : ClosedSkeleton12 w592_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_8 : List Int := [-6,-6,-6,1,1,6,1,6,6,1,1,-6]
private theorem k592_8 : ClosedSkeleton12 w592_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_9 : List Int := [6,6,6,1,1,6,1,6,6,1,1,-6]
private theorem k592_9 : ClosedSkeleton12 w592_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_10 : List Int := [1,-6,-1,6,1,6,1,6,6,1,1,-6]
private theorem k592_10 : ClosedSkeleton12 w592_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_11 : List Int := [1,-6,1,6,1,6,1,6,6,1,1,-6]
private theorem k592_11 : ClosedSkeleton12 w592_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_12 : List Int := [6,6,1,1,6,6,1,6,6,1,1,-6]
private theorem k592_12 : ClosedSkeleton12 w592_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_13 : List Int := [1,1,6,6,6,6,1,6,6,1,1,-6]
private theorem k592_13 : ClosedSkeleton12 w592_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 28 (by decide +kernel))
def bucket592 : List (List Int) := [w592_0,w592_1,w592_2,w592_3,w592_4,w592_5,w592_6,w592_7,w592_8,w592_9,w592_10,w592_11,w592_12,w592_13]
private theorem cov592 : dfaShardWords suffix592 6 = bucket592 := by decide +kernel
theorem close592 (v : List Int) (hv : v ∈ dfaShardWords suffix592 6) : ClosedSkeleton12 v := by
  rw [cov592] at hv
  simp only [bucket592,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k592_0
  · exact hv.symm ▸ k592_1
  · exact hv.symm ▸ k592_2
  · exact hv.symm ▸ k592_3
  · exact hv.symm ▸ k592_4
  · exact hv.symm ▸ k592_5
  · exact hv.symm ▸ k592_6
  · exact hv.symm ▸ k592_7
  · exact hv.symm ▸ k592_8
  · exact hv.symm ▸ k592_9
  · exact hv.symm ▸ k592_10
  · exact hv.symm ▸ k592_11
  · exact hv.symm ▸ k592_12
  · exact hv.symm ▸ k592_13
#print axioms close592
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix593 : List Int := [6,6,6,1,1,-6]
private def w593_0 : List Int := [6,6,-1,-6,-1,-1,6,6,6,1,1,-6]
private theorem k593_0 : ClosedSkeleton12 w593_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_1 : List Int := [-1,-1,6,-1,-6,-1,6,6,6,1,1,-6]
private theorem k593_1 : ClosedSkeleton12 w593_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_2 : List Int := [1,6,-1,6,6,-1,6,6,6,1,1,-6]
private theorem k593_2 : ClosedSkeleton12 w593_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_3 : List Int := [-1,6,1,1,1,1,6,6,6,1,1,-6]
private theorem k593_3 : ClosedSkeleton12 w593_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w593_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_3 28 (by decide +kernel))
private def w593_4 : List Int := [-6,-6,-6,-1,6,1,6,6,6,1,1,-6]
private theorem k593_4 : ClosedSkeleton12 w593_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w593_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_4 28 (by decide +kernel))
private def w593_5 : List Int := [6,6,6,-1,6,1,6,6,6,1,1,-6]
private theorem k593_5 : ClosedSkeleton12 w593_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_5 28 (by decide +kernel))
private def w593_6 : List Int := [-1,-6,-6,-1,-1,6,6,6,6,1,1,-6]
private theorem k593_6 : ClosedSkeleton12 w593_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_7 : List Int := [-6,1,1,-6,1,6,6,6,6,1,1,-6]
private theorem k593_7 : ClosedSkeleton12 w593_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_7 28 (by decide +kernel))
private def w593_8 : List Int := [1,1,-6,-6,1,6,6,6,6,1,1,-6]
private theorem k593_8 : ClosedSkeleton12 w593_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_9 : List Int := [-1,6,-1,-1,6,6,6,6,6,1,1,-6]
private theorem k593_9 : ClosedSkeleton12 w593_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_10 : List Int := [-6,-1,-6,1,6,6,6,6,6,1,1,-6]
private theorem k593_10 : ClosedSkeleton12 w593_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket593 : List (List Int) := [w593_0,w593_1,w593_2,w593_3,w593_4,w593_5,w593_6,w593_7,w593_8,w593_9,w593_10]
private theorem cov593 : dfaShardWords suffix593 6 = bucket593 := by decide +kernel
theorem close593 (v : List Int) (hv : v ∈ dfaShardWords suffix593 6) : ClosedSkeleton12 v := by
  rw [cov593] at hv
  simp only [bucket593,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k593_0
  · exact hv.symm ▸ k593_1
  · exact hv.symm ▸ k593_2
  · exact hv.symm ▸ k593_3
  · exact hv.symm ▸ k593_4
  · exact hv.symm ▸ k593_5
  · exact hv.symm ▸ k593_6
  · exact hv.symm ▸ k593_7
  · exact hv.symm ▸ k593_8
  · exact hv.symm ▸ k593_9
  · exact hv.symm ▸ k593_10
#print axioms close593
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix594 : List Int := [-1,-1,-1,-6,1,-6]
private def w594_0 : List Int := [6,1,-6,-6,-1,-1,-1,-1,-1,-6,1,-6]
private theorem k594_0 : ClosedSkeleton12 w594_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_1 : List Int := [1,6,6,-1,-6,-1,-1,-1,-1,-6,1,-6]
private theorem k594_1 : ClosedSkeleton12 w594_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_2 : List Int := [1,6,6,1,-6,-1,-1,-1,-1,-6,1,-6]
private theorem k594_2 : ClosedSkeleton12 w594_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_3 : List Int := [1,1,1,1,6,-1,-1,-1,-1,-6,1,-6]
private theorem k594_3 : ClosedSkeleton12 w594_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_4 : List Int := [6,1,-6,-1,-1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_4 : ClosedSkeleton12 w594_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_5 : List Int := [6,6,1,-6,-1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_5 : ClosedSkeleton12 w594_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w594_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w594_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w594_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w594_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w594_5 28 (by decide +kernel))
private def w594_6 : List Int := [-6,1,-6,1,1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_6 : ClosedSkeleton12 w594_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_7 : List Int := [-6,-6,1,-6,1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_7 : ClosedSkeleton12 w594_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_8 : List Int := [1,1,6,-1,-6,-6,-1,-1,-1,-6,1,-6]
private theorem k594_8 : ClosedSkeleton12 w594_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_9 : List Int := [1,6,-1,-6,-6,-6,-1,-1,-1,-6,1,-6]
private theorem k594_9 : ClosedSkeleton12 w594_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_10 : List Int := [6,6,-1,-6,-1,6,-1,-1,-1,-6,1,-6]
private theorem k594_10 : ClosedSkeleton12 w594_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_11 : List Int := [-6,-1,-6,1,1,6,-1,-1,-1,-6,1,-6]
private theorem k594_11 : ClosedSkeleton12 w594_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_12 : List Int := [1,6,-1,6,6,6,-1,-1,-1,-6,1,-6]
private theorem k594_12 : ClosedSkeleton12 w594_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket594 : List (List Int) := [w594_0,w594_1,w594_2,w594_3,w594_4,w594_5,w594_6,w594_7,w594_8,w594_9,w594_10,w594_11,w594_12]
private theorem cov594 : dfaShardWords suffix594 6 = bucket594 := by decide +kernel
theorem close594 (v : List Int) (hv : v ∈ dfaShardWords suffix594 6) : ClosedSkeleton12 v := by
  rw [cov594] at hv
  simp only [bucket594,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k594_0
  · exact hv.symm ▸ k594_1
  · exact hv.symm ▸ k594_2
  · exact hv.symm ▸ k594_3
  · exact hv.symm ▸ k594_4
  · exact hv.symm ▸ k594_5
  · exact hv.symm ▸ k594_6
  · exact hv.symm ▸ k594_7
  · exact hv.symm ▸ k594_8
  · exact hv.symm ▸ k594_9
  · exact hv.symm ▸ k594_10
  · exact hv.symm ▸ k594_11
  · exact hv.symm ▸ k594_12
#print axioms close594
end AK3.Cost13.Batch
