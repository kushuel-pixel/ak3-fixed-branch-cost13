import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix752 : List Int := [6,1,6,-1,-1,6]
private def w752_0 : List Int := [6,1,-6,-6,-1,-1,6,1,6,-1,-1,6]
private theorem k752_0 : ClosedSkeleton12 w752_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_1 : List Int := [1,6,6,-1,-6,-1,6,1,6,-1,-1,6]
private theorem k752_1 : ClosedSkeleton12 w752_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_2 : List Int := [1,6,6,1,-6,-1,6,1,6,-1,-1,6]
private theorem k752_2 : ClosedSkeleton12 w752_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_3 : List Int := [1,1,1,1,6,-1,6,1,6,-1,-1,6]
private theorem k752_3 : ClosedSkeleton12 w752_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_4 : List Int := [1,-6,-1,-6,1,1,6,1,6,-1,-1,6]
private theorem k752_4 : ClosedSkeleton12 w752_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_5 : List Int := [1,-6,1,-6,1,1,6,1,6,-1,-1,6]
private theorem k752_5 : ClosedSkeleton12 w752_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_6 : List Int := [6,-1,-1,-6,-6,1,6,1,6,-1,-1,6]
private theorem k752_6 : ClosedSkeleton12 w752_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_7 : List Int := [-6,-6,-1,-1,6,1,6,1,6,-1,-1,6]
private theorem k752_7 : ClosedSkeleton12 w752_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_8 : List Int := [6,6,-1,-6,-1,6,6,1,6,-1,-1,6]
private theorem k752_8 : ClosedSkeleton12 w752_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_9 : List Int := [-6,-1,-6,1,1,6,6,1,6,-1,-1,6]
private theorem k752_9 : ClosedSkeleton12 w752_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_10 : List Int := [1,6,-1,6,6,6,6,1,6,-1,-1,6]
private theorem k752_10 : ClosedSkeleton12 w752_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w752_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w752_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w752_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w752_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w752_10 28 (by decide +kernel))
def bucket752 : List (List Int) := [w752_0,w752_1,w752_2,w752_3,w752_4,w752_5,w752_6,w752_7,w752_8,w752_9,w752_10]
private theorem cov752 : dfaShardWords suffix752 6 = bucket752 := by decide +kernel
theorem close752 (v : List Int) (hv : v ∈ dfaShardWords suffix752 6) : ClosedSkeleton12 v := by
  rw [cov752] at hv
  simp only [bucket752,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k752_0
  · exact hv.symm ▸ k752_1
  · exact hv.symm ▸ k752_2
  · exact hv.symm ▸ k752_3
  · exact hv.symm ▸ k752_4
  · exact hv.symm ▸ k752_5
  · exact hv.symm ▸ k752_6
  · exact hv.symm ▸ k752_7
  · exact hv.symm ▸ k752_8
  · exact hv.symm ▸ k752_9
  · exact hv.symm ▸ k752_10
#print axioms close752
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix753 : List Int := [-1,6,6,-1,-1,6]
private def w753_0 : List Int := [-6,-1,-1,6,-1,-1,-1,6,6,-1,-1,6]
private theorem k753_0 : ClosedSkeleton12 w753_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_1 : List Int := [6,1,-6,-1,-6,-1,-1,6,6,-1,-1,6]
private theorem k753_1 : ClosedSkeleton12 w753_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w753_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_1 28 (by decide +kernel))
private def w753_2 : List Int := [6,6,1,-6,-6,-1,-1,6,6,-1,-1,6]
private theorem k753_2 : ClosedSkeleton12 w753_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_3 : List Int := [-1,-6,1,1,6,-1,-1,6,6,-1,-1,6]
private theorem k753_3 : ClosedSkeleton12 w753_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_4 : List Int := [1,6,1,6,-1,-6,-1,6,6,-1,-1,6]
private theorem k753_4 : ClosedSkeleton12 w753_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w753_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_4 28 (by decide +kernel))
private def w753_5 : List Int := [6,1,6,6,-1,-6,-1,6,6,-1,-1,6]
private theorem k753_5 : ClosedSkeleton12 w753_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w753_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_5 28 (by decide +kernel))
private def w753_6 : List Int := [-1,6,-1,-6,1,-6,-1,6,6,-1,-1,6]
private theorem k753_6 : ClosedSkeleton12 w753_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_7 : List Int := [1,6,-1,6,1,-6,-1,6,6,-1,-1,6]
private theorem k753_7 : ClosedSkeleton12 w753_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_8 : List Int := [6,6,-1,-1,-6,-6,-1,6,6,-1,-1,6]
private theorem k753_8 : ClosedSkeleton12 w753_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_9 : List Int := [-1,6,6,-1,-6,-6,-1,6,6,-1,-1,6]
private theorem k753_9 : ClosedSkeleton12 w753_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_10 : List Int := [-6,1,1,1,1,6,-1,6,6,-1,-1,6]
private theorem k753_10 : ClosedSkeleton12 w753_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w753_11 : List Int := [1,1,-6,1,1,6,-1,6,6,-1,-1,6]
private theorem k753_11 : ClosedSkeleton12 w753_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w753_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w753_11 28 (by decide +kernel))
def bucket753 : List (List Int) := [w753_0,w753_1,w753_2,w753_3,w753_4,w753_5,w753_6,w753_7,w753_8,w753_9,w753_10,w753_11]
private theorem cov753 : dfaShardWords suffix753 6 = bucket753 := by decide +kernel
theorem close753 (v : List Int) (hv : v ∈ dfaShardWords suffix753 6) : ClosedSkeleton12 v := by
  rw [cov753] at hv
  simp only [bucket753,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k753_0
  · exact hv.symm ▸ k753_1
  · exact hv.symm ▸ k753_2
  · exact hv.symm ▸ k753_3
  · exact hv.symm ▸ k753_4
  · exact hv.symm ▸ k753_5
  · exact hv.symm ▸ k753_6
  · exact hv.symm ▸ k753_7
  · exact hv.symm ▸ k753_8
  · exact hv.symm ▸ k753_9
  · exact hv.symm ▸ k753_10
  · exact hv.symm ▸ k753_11
#print axioms close753
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix754 : List Int := [1,6,6,-1,-1,6]
private def w754_0 : List Int := [-6,-1,-1,6,1,1,1,6,6,-1,-1,6]
private theorem k754_0 : ClosedSkeleton12 w754_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_1 : List Int := [6,1,-6,-1,-6,1,1,6,6,-1,-1,6]
private theorem k754_1 : ClosedSkeleton12 w754_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_2 : List Int := [6,6,1,-6,-6,1,1,6,6,-1,-1,6]
private theorem k754_2 : ClosedSkeleton12 w754_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_3 : List Int := [-1,-6,1,1,6,1,1,6,6,-1,-1,6]
private theorem k754_3 : ClosedSkeleton12 w754_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_4 : List Int := [1,6,1,6,-1,-6,1,6,6,-1,-1,6]
private theorem k754_4 : ClosedSkeleton12 w754_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_5 : List Int := [6,1,6,6,-1,-6,1,6,6,-1,-1,6]
private theorem k754_5 : ClosedSkeleton12 w754_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_6 : List Int := [-1,6,-1,-6,1,-6,1,6,6,-1,-1,6]
private theorem k754_6 : ClosedSkeleton12 w754_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w754_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_6 28 (by decide +kernel))
private def w754_7 : List Int := [1,6,-1,6,1,-6,1,6,6,-1,-1,6]
private theorem k754_7 : ClosedSkeleton12 w754_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_8 : List Int := [6,6,-1,-1,-6,-6,1,6,6,-1,-1,6]
private theorem k754_8 : ClosedSkeleton12 w754_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w754_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 28 (by decide +kernel))
private def w754_9 : List Int := [-1,6,6,-1,-6,-6,1,6,6,-1,-1,6]
private theorem k754_9 : ClosedSkeleton12 w754_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_10 : List Int := [-6,1,1,1,1,6,1,6,6,-1,-1,6]
private theorem k754_10 : ClosedSkeleton12 w754_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_11 : List Int := [1,1,-6,1,1,6,1,6,6,-1,-1,6]
private theorem k754_11 : ClosedSkeleton12 w754_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 28 (by decide +kernel))
def bucket754 : List (List Int) := [w754_0,w754_1,w754_2,w754_3,w754_4,w754_5,w754_6,w754_7,w754_8,w754_9,w754_10,w754_11]
private theorem cov754 : dfaShardWords suffix754 6 = bucket754 := by decide +kernel
theorem close754 (v : List Int) (hv : v ∈ dfaShardWords suffix754 6) : ClosedSkeleton12 v := by
  rw [cov754] at hv
  simp only [bucket754,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k754_0
  · exact hv.symm ▸ k754_1
  · exact hv.symm ▸ k754_2
  · exact hv.symm ▸ k754_3
  · exact hv.symm ▸ k754_4
  · exact hv.symm ▸ k754_5
  · exact hv.symm ▸ k754_6
  · exact hv.symm ▸ k754_7
  · exact hv.symm ▸ k754_8
  · exact hv.symm ▸ k754_9
  · exact hv.symm ▸ k754_10
  · exact hv.symm ▸ k754_11
#print axioms close754
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix755 : List Int := [6,6,6,-1,-1,6]
private def w755_0 : List Int := [-1,-6,-1,-1,-1,-1,6,6,6,-1,-1,6]
private theorem k755_0 : ClosedSkeleton12 w755_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w755_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_0 28 (by decide +kernel))
private def w755_1 : List Int := [-1,-1,-1,-6,-1,-1,6,6,6,-1,-1,6]
private theorem k755_1 : ClosedSkeleton12 w755_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w755_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_1 28 (by decide +kernel))
private def w755_2 : List Int := [1,1,1,-6,-1,-1,6,6,6,-1,-1,6]
private theorem k755_2 : ClosedSkeleton12 w755_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_3 : List Int := [-6,-6,-6,-1,-6,-1,6,6,6,-1,-1,6]
private theorem k755_3 : ClosedSkeleton12 w755_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_4 : List Int := [6,6,6,-1,-6,-1,6,6,6,-1,-1,6]
private theorem k755_4 : ClosedSkeleton12 w755_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_5 : List Int := [-6,-1,-6,-6,-6,-1,6,6,6,-1,-1,6]
private theorem k755_5 : ClosedSkeleton12 w755_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_6 : List Int := [-6,-1,6,6,6,-1,6,6,6,-1,-1,6]
private theorem k755_6 : ClosedSkeleton12 w755_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_7 : List Int := [6,-1,-1,-1,6,1,6,6,6,-1,-1,6]
private theorem k755_7 : ClosedSkeleton12 w755_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_8 : List Int := [6,1,1,1,6,1,6,6,6,-1,-1,6]
private theorem k755_8 : ClosedSkeleton12 w755_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_9 : List Int := [6,-1,-1,-6,-1,6,6,6,6,-1,-1,6]
private theorem k755_9 : ClosedSkeleton12 w755_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_10 : List Int := [-6,1,6,-1,6,6,6,6,6,-1,-1,6]
private theorem k755_10 : ClosedSkeleton12 w755_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_11 : List Int := [-6,1,6,1,6,6,6,6,6,-1,-1,6]
private theorem k755_11 : ClosedSkeleton12 w755_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_12 : List Int := [6,6,1,6,6,6,6,6,6,-1,-1,6]
private theorem k755_12 : ClosedSkeleton12 w755_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w755_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_12 28 (by decide +kernel))
def bucket755 : List (List Int) := [w755_0,w755_1,w755_2,w755_3,w755_4,w755_5,w755_6,w755_7,w755_8,w755_9,w755_10,w755_11,w755_12]
private theorem cov755 : dfaShardWords suffix755 6 = bucket755 := by decide +kernel
theorem close755 (v : List Int) (hv : v ∈ dfaShardWords suffix755 6) : ClosedSkeleton12 v := by
  rw [cov755] at hv
  simp only [bucket755,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k755_0
  · exact hv.symm ▸ k755_1
  · exact hv.symm ▸ k755_2
  · exact hv.symm ▸ k755_3
  · exact hv.symm ▸ k755_4
  · exact hv.symm ▸ k755_5
  · exact hv.symm ▸ k755_6
  · exact hv.symm ▸ k755_7
  · exact hv.symm ▸ k755_8
  · exact hv.symm ▸ k755_9
  · exact hv.symm ▸ k755_10
  · exact hv.symm ▸ k755_11
  · exact hv.symm ▸ k755_12
#print axioms close755
end AK3.Cost13.Batch
