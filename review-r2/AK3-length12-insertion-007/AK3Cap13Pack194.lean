import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix780 : List Int := [-1,-6,-6,-6,-1,6]
private def w780_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-6,-6,-6,-1,6]
private theorem k780_0 : ClosedSkeleton12 w780_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-6,-6,-6,-1,6]
private theorem k780_1 : ClosedSkeleton12 w780_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_2 : List Int := [-6,1,6,-1,-1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_2 : ClosedSkeleton12 w780_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_3 : List Int := [6,6,1,6,-1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_3 : ClosedSkeleton12 w780_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_4 : List Int := [-6,1,6,1,1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_4 : ClosedSkeleton12 w780_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_5 : List Int := [6,6,1,6,1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_5 : ClosedSkeleton12 w780_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 28 (by decide +kernel))
private def w780_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-6,-6,-6,-1,6]
private theorem k780_6 : ClosedSkeleton12 w780_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_7 : List Int := [-6,-6,1,-6,-1,6,-1,-6,-6,-6,-1,6]
private theorem k780_7 : ClosedSkeleton12 w780_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_7 28 (by decide +kernel))
private def w780_8 : List Int := [6,1,-6,1,1,6,-1,-6,-6,-6,-1,6]
private theorem k780_8 : ClosedSkeleton12 w780_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w780_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_8 28 (by decide +kernel))
private def w780_9 : List Int := [-1,-6,-1,6,6,6,-1,-6,-6,-6,-1,6]
private theorem k780_9 : ClosedSkeleton12 w780_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket780 : List (List Int) := [w780_0,w780_1,w780_2,w780_3,w780_4,w780_5,w780_6,w780_7,w780_8,w780_9]
private theorem cov780 : dfaShardWords suffix780 6 = bucket780 := by decide +kernel
theorem close780 (v : List Int) (hv : v ∈ dfaShardWords suffix780 6) : ClosedSkeleton12 v := by
  rw [cov780] at hv
  simp only [bucket780,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k780_0
  · exact hv.symm ▸ k780_1
  · exact hv.symm ▸ k780_2
  · exact hv.symm ▸ k780_3
  · exact hv.symm ▸ k780_4
  · exact hv.symm ▸ k780_5
  · exact hv.symm ▸ k780_6
  · exact hv.symm ▸ k780_7
  · exact hv.symm ▸ k780_8
  · exact hv.symm ▸ k780_9
#print axioms close780
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix781 : List Int := [1,-6,-6,-6,-1,6]
private def w781_0 : List Int := [-6,1,1,1,1,1,1,-6,-6,-6,-1,6]
private theorem k781_0 : ClosedSkeleton12 w781_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_1 : List Int := [1,1,-6,1,1,1,1,-6,-6,-6,-1,6]
private theorem k781_1 : ClosedSkeleton12 w781_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w781_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_1 28 (by decide +kernel))
private def w781_2 : List Int := [1,-6,-6,-6,1,-6,1,-6,-6,-6,-1,6]
private theorem k781_2 : ClosedSkeleton12 w781_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_2 28 (by decide +kernel))
private def w781_3 : List Int := [1,6,6,6,1,-6,1,-6,-6,-6,-1,6]
private theorem k781_3 : ClosedSkeleton12 w781_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_4 : List Int := [-1,6,-1,-1,-1,6,1,-6,-6,-6,-1,6]
private theorem k781_4 : ClosedSkeleton12 w781_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_5 : List Int := [-1,6,1,1,1,6,1,-6,-6,-6,-1,6]
private theorem k781_5 : ClosedSkeleton12 w781_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_6 : List Int := [-6,-6,-6,-1,6,6,1,-6,-6,-6,-1,6]
private theorem k781_6 : ClosedSkeleton12 w781_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_7 : List Int := [6,6,6,-1,6,6,1,-6,-6,-6,-1,6]
private theorem k781_7 : ClosedSkeleton12 w781_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket781 : List (List Int) := [w781_0,w781_1,w781_2,w781_3,w781_4,w781_5,w781_6,w781_7]
private theorem cov781 : dfaShardWords suffix781 6 = bucket781 := by decide +kernel
theorem close781 (v : List Int) (hv : v ∈ dfaShardWords suffix781 6) : ClosedSkeleton12 v := by
  rw [cov781] at hv
  simp only [bucket781,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k781_0
  · exact hv.symm ▸ k781_1
  · exact hv.symm ▸ k781_2
  · exact hv.symm ▸ k781_3
  · exact hv.symm ▸ k781_4
  · exact hv.symm ▸ k781_5
  · exact hv.symm ▸ k781_6
  · exact hv.symm ▸ k781_7
#print axioms close781
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix782 : List Int := [-6,-6,-6,-6,-1,6]
private def w782_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-6,-6,-6,-1,6]
private theorem k782_0 : ClosedSkeleton12 w782_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_1 : List Int := [-6,1,1,6,-1,-1,-6,-6,-6,-6,-1,6]
private theorem k782_1 : ClosedSkeleton12 w782_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_2 : List Int := [6,1,6,-1,-6,-1,-6,-6,-6,-6,-1,6]
private theorem k782_2 : ClosedSkeleton12 w782_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_3 : List Int := [1,-6,-1,-1,6,-1,-6,-6,-6,-6,-1,6]
private theorem k782_3 : ClosedSkeleton12 w782_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_4 : List Int := [1,-6,1,1,6,-1,-6,-6,-6,-6,-1,6]
private theorem k782_4 : ClosedSkeleton12 w782_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_5 : List Int := [1,1,1,1,1,1,-6,-6,-6,-6,-1,6]
private theorem k782_5 : ClosedSkeleton12 w782_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_6 : List Int := [6,6,-1,-6,-6,1,-6,-6,-6,-6,-1,6]
private theorem k782_6 : ClosedSkeleton12 w782_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_7 : List Int := [1,6,1,-6,-1,-6,-6,-6,-6,-6,-1,6]
private theorem k782_7 : ClosedSkeleton12 w782_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_8 : List Int := [6,-1,-6,-6,1,-6,-6,-6,-6,-6,-1,6]
private theorem k782_8 : ClosedSkeleton12 w782_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_9 : List Int := [6,-1,6,6,1,-6,-6,-6,-6,-6,-1,6]
private theorem k782_9 : ClosedSkeleton12 w782_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w782_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 28 (by decide +kernel))
private def w782_10 : List Int := [-1,6,6,1,-6,-6,-6,-6,-6,-6,-1,6]
private theorem k782_10 : ClosedSkeleton12 w782_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w782_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w782_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_10 28 (by decide +kernel))
private def w782_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-1,6]
private theorem k782_11 : ClosedSkeleton12 w782_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket782 : List (List Int) := [w782_0,w782_1,w782_2,w782_3,w782_4,w782_5,w782_6,w782_7,w782_8,w782_9,w782_10,w782_11]
private theorem cov782 : dfaShardWords suffix782 6 = bucket782 := by decide +kernel
theorem close782 (v : List Int) (hv : v ∈ dfaShardWords suffix782 6) : ClosedSkeleton12 v := by
  rw [cov782] at hv
  simp only [bucket782,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k782_0
  · exact hv.symm ▸ k782_1
  · exact hv.symm ▸ k782_2
  · exact hv.symm ▸ k782_3
  · exact hv.symm ▸ k782_4
  · exact hv.symm ▸ k782_5
  · exact hv.symm ▸ k782_6
  · exact hv.symm ▸ k782_7
  · exact hv.symm ▸ k782_8
  · exact hv.symm ▸ k782_9
  · exact hv.symm ▸ k782_10
  · exact hv.symm ▸ k782_11
#print axioms close782
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix783 : List Int := [-1,-1,-1,6,-1,6]
private def w783_0 : List Int := [6,-1,-6,-6,-1,-1,-1,-1,-1,6,-1,6]
private theorem k783_0 : ClosedSkeleton12 w783_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_1 : List Int := [6,-1,6,6,-1,-1,-1,-1,-1,6,-1,6]
private theorem k783_1 : ClosedSkeleton12 w783_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w783_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 28 (by decide +kernel))
private def w783_2 : List Int := [1,-6,-6,1,-6,-1,-1,-1,-1,6,-1,6]
private theorem k783_2 : ClosedSkeleton12 w783_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_3 : List Int := [-6,-1,6,-1,-1,6,-1,-1,-1,6,-1,6]
private theorem k783_3 : ClosedSkeleton12 w783_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_4 : List Int := [1,-6,-6,-6,-1,6,-1,-1,-1,6,-1,6]
private theorem k783_4 : ClosedSkeleton12 w783_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_5 : List Int := [1,6,6,6,-1,6,-1,-1,-1,6,-1,6]
private theorem k783_5 : ClosedSkeleton12 w783_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_6 : List Int := [-1,-6,-6,-6,1,6,-1,-1,-1,6,-1,6]
private theorem k783_6 : ClosedSkeleton12 w783_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_7 : List Int := [6,6,-1,6,1,6,-1,-1,-1,6,-1,6]
private theorem k783_7 : ClosedSkeleton12 w783_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_8 : List Int := [-1,6,6,6,1,6,-1,-1,-1,6,-1,6]
private theorem k783_8 : ClosedSkeleton12 w783_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_9 : List Int := [-6,-1,-1,-1,6,6,-1,-1,-1,6,-1,6]
private theorem k783_9 : ClosedSkeleton12 w783_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_10 : List Int := [-6,1,1,1,6,6,-1,-1,-1,6,-1,6]
private theorem k783_10 : ClosedSkeleton12 w783_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_11 : List Int := [1,1,-6,1,6,6,-1,-1,-1,6,-1,6]
private theorem k783_11 : ClosedSkeleton12 w783_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w783_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w783_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w783_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w783_11 28 (by decide +kernel))
def bucket783 : List (List Int) := [w783_0,w783_1,w783_2,w783_3,w783_4,w783_5,w783_6,w783_7,w783_8,w783_9,w783_10,w783_11]
private theorem cov783 : dfaShardWords suffix783 6 = bucket783 := by decide +kernel
theorem close783 (v : List Int) (hv : v ∈ dfaShardWords suffix783 6) : ClosedSkeleton12 v := by
  rw [cov783] at hv
  simp only [bucket783,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k783_0
  · exact hv.symm ▸ k783_1
  · exact hv.symm ▸ k783_2
  · exact hv.symm ▸ k783_3
  · exact hv.symm ▸ k783_4
  · exact hv.symm ▸ k783_5
  · exact hv.symm ▸ k783_6
  · exact hv.symm ▸ k783_7
  · exact hv.symm ▸ k783_8
  · exact hv.symm ▸ k783_9
  · exact hv.symm ▸ k783_10
  · exact hv.symm ▸ k783_11
#print axioms close783
end AK3.Cost13.Batch
