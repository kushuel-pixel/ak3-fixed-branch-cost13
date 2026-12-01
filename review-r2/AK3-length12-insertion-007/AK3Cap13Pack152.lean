import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix611 : List Int := [6,6,1,-6,1,-6]
private def w611_0 : List Int := [-1,-6,-1,-6,-1,-1,6,6,1,-6,1,-6]
private theorem k611_0 : ClosedSkeleton12 w611_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_1 : List Int := [-6,1,6,6,-1,-1,6,6,1,-6,1,-6]
private theorem k611_1 : ClosedSkeleton12 w611_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_2 : List Int := [-1,-6,-6,-1,-6,-1,6,6,1,-6,1,-6]
private theorem k611_2 : ClosedSkeleton12 w611_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_3 : List Int := [1,-6,-6,-1,6,-1,6,6,1,-6,1,-6]
private theorem k611_3 : ClosedSkeleton12 w611_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_4 : List Int := [-1,6,-1,-6,1,1,6,6,1,-6,1,-6]
private theorem k611_4 : ClosedSkeleton12 w611_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_5 : List Int := [1,6,-1,6,1,1,6,6,1,-6,1,-6]
private theorem k611_5 : ClosedSkeleton12 w611_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 28 (by decide +kernel))
private def w611_6 : List Int := [6,6,-1,-1,-6,1,6,6,1,-6,1,-6]
private theorem k611_6 : ClosedSkeleton12 w611_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_6 28 (by decide +kernel))
private def w611_7 : List Int := [-1,6,6,-1,-6,1,6,6,1,-6,1,-6]
private theorem k611_7 : ClosedSkeleton12 w611_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_8 : List Int := [-6,-1,-1,6,6,1,6,6,1,-6,1,-6]
private theorem k611_8 : ClosedSkeleton12 w611_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket611 : List (List Int) := [w611_0,w611_1,w611_2,w611_3,w611_4,w611_5,w611_6,w611_7,w611_8]
private theorem cov611 : dfaShardWords suffix611 6 = bucket611 := by decide +kernel
theorem close611 (v : List Int) (hv : v ∈ dfaShardWords suffix611 6) : ClosedSkeleton12 v := by
  rw [cov611] at hv
  simp only [bucket611,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k611_0
  · exact hv.symm ▸ k611_1
  · exact hv.symm ▸ k611_2
  · exact hv.symm ▸ k611_3
  · exact hv.symm ▸ k611_4
  · exact hv.symm ▸ k611_5
  · exact hv.symm ▸ k611_6
  · exact hv.symm ▸ k611_7
  · exact hv.symm ▸ k611_8
#print axioms close611
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix612 : List Int := [-1,-1,-6,-6,1,-6]
private def w612_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,-1,-6,-6,1,-6]
private theorem k612_0 : ClosedSkeleton12 w612_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_1 : ClosedSkeleton12 w612_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_2 : List Int := [-1,6,1,1,-6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_2 : ClosedSkeleton12 w612_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_3 : List Int := [1,6,1,1,6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_3 : ClosedSkeleton12 w612_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_4 : List Int := [6,1,6,1,6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_4 : ClosedSkeleton12 w612_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_5 : List Int := [6,-1,-6,-6,-1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_5 : ClosedSkeleton12 w612_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w612_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w612_5 28 (by decide +kernel))
private def w612_6 : List Int := [6,-1,6,6,-1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_6 : ClosedSkeleton12 w612_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_7 : List Int := [6,1,1,1,1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_7 : ClosedSkeleton12 w612_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_8 : List Int := [-1,-6,1,-6,1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_8 : ClosedSkeleton12 w612_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_9 : List Int := [1,-6,-6,1,-6,-6,-1,-1,-6,-6,1,-6]
private theorem k612_9 : ClosedSkeleton12 w612_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w612_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 28 (by decide +kernel))
private def w612_10 : List Int := [-1,-1,6,-1,-1,6,-1,-1,-6,-6,1,-6]
private theorem k612_10 : ClosedSkeleton12 w612_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_11 : List Int := [-1,6,-1,6,-1,6,-1,-1,-6,-6,1,-6]
private theorem k612_11 : ClosedSkeleton12 w612_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_12 : List Int := [1,-6,-1,-6,1,6,-1,-1,-6,-6,1,-6]
private theorem k612_12 : ClosedSkeleton12 w612_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_13 : List Int := [1,-6,1,-6,1,6,-1,-1,-6,-6,1,-6]
private theorem k612_13 : ClosedSkeleton12 w612_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_14 : List Int := [-6,-6,-1,-1,6,6,-1,-1,-6,-6,1,-6]
private theorem k612_14 : ClosedSkeleton12 w612_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket612 : List (List Int) := [w612_0,w612_1,w612_2,w612_3,w612_4,w612_5,w612_6,w612_7,w612_8,w612_9,w612_10,w612_11,w612_12,w612_13,w612_14]
private theorem cov612 : dfaShardWords suffix612 6 = bucket612 := by decide +kernel
theorem close612 (v : List Int) (hv : v ∈ dfaShardWords suffix612 6) : ClosedSkeleton12 v := by
  rw [cov612] at hv
  simp only [bucket612,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k612_0
  · exact hv.symm ▸ k612_1
  · exact hv.symm ▸ k612_2
  · exact hv.symm ▸ k612_3
  · exact hv.symm ▸ k612_4
  · exact hv.symm ▸ k612_5
  · exact hv.symm ▸ k612_6
  · exact hv.symm ▸ k612_7
  · exact hv.symm ▸ k612_8
  · exact hv.symm ▸ k612_9
  · exact hv.symm ▸ k612_10
  · exact hv.symm ▸ k612_11
  · exact hv.symm ▸ k612_12
  · exact hv.symm ▸ k612_13
  · exact hv.symm ▸ k612_14
#print axioms close612
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix613 : List Int := [-6,-1,-6,-6,1,-6]
private def w613_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,-1,-6,-6,1,-6]
private theorem k613_0 : ClosedSkeleton12 w613_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,-1,-6,-6,1,-6]
private theorem k613_1 : ClosedSkeleton12 w613_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_2 : List Int := [1,1,1,-6,-1,-1,-6,-1,-6,-6,1,-6]
private theorem k613_2 : ClosedSkeleton12 w613_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w613_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 28 (by decide +kernel))
private def w613_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_3 : ClosedSkeleton12 w613_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 28 (by decide +kernel))
private def w613_4 : List Int := [6,6,6,-1,-6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_4 : ClosedSkeleton12 w613_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_5 : ClosedSkeleton12 w613_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_6 : List Int := [-6,-1,6,6,6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_6 : ClosedSkeleton12 w613_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_7 : List Int := [6,-1,-1,-1,6,1,-6,-1,-6,-6,1,-6]
private theorem k613_7 : ClosedSkeleton12 w613_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_8 : List Int := [6,1,1,1,6,1,-6,-1,-6,-6,1,-6]
private theorem k613_8 : ClosedSkeleton12 w613_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_9 : List Int := [-6,-1,-1,6,-1,-6,-6,-1,-6,-6,1,-6]
private theorem k613_9 : ClosedSkeleton12 w613_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_9 28 (by decide +kernel))
private def w613_10 : List Int := [-6,-1,-1,6,1,-6,-6,-1,-6,-6,1,-6]
private theorem k613_10 : ClosedSkeleton12 w613_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_11 : List Int := [6,1,-6,-1,-6,-6,-6,-1,-6,-6,1,-6]
private theorem k613_11 : ClosedSkeleton12 w613_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 28 (by decide +kernel))
private def w613_12 : List Int := [6,6,1,-6,-6,-6,-6,-1,-6,-6,1,-6]
private theorem k613_12 : ClosedSkeleton12 w613_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket613 : List (List Int) := [w613_0,w613_1,w613_2,w613_3,w613_4,w613_5,w613_6,w613_7,w613_8,w613_9,w613_10,w613_11,w613_12]
private theorem cov613 : dfaShardWords suffix613 6 = bucket613 := by decide +kernel
theorem close613 (v : List Int) (hv : v ∈ dfaShardWords suffix613 6) : ClosedSkeleton12 v := by
  rw [cov613] at hv
  simp only [bucket613,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k613_0
  · exact hv.symm ▸ k613_1
  · exact hv.symm ▸ k613_2
  · exact hv.symm ▸ k613_3
  · exact hv.symm ▸ k613_4
  · exact hv.symm ▸ k613_5
  · exact hv.symm ▸ k613_6
  · exact hv.symm ▸ k613_7
  · exact hv.symm ▸ k613_8
  · exact hv.symm ▸ k613_9
  · exact hv.symm ▸ k613_10
  · exact hv.symm ▸ k613_11
  · exact hv.symm ▸ k613_12
#print axioms close613
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix614 : List Int := [6,-1,-6,-6,1,-6]
private def w614_0 : List Int := [-6,1,6,-1,-1,-1,6,-1,-6,-6,1,-6]
private theorem k614_0 : ClosedSkeleton12 w614_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_1 : List Int := [6,6,1,6,-1,-1,6,-1,-6,-6,1,-6]
private theorem k614_1 : ClosedSkeleton12 w614_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_2 : List Int := [-1,-6,-1,-6,-6,-1,6,-1,-6,-6,1,-6]
private theorem k614_2 : ClosedSkeleton12 w614_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_3 : List Int := [1,1,-6,-1,6,-1,6,-1,-6,-6,1,-6]
private theorem k614_3 : ClosedSkeleton12 w614_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_4 : List Int := [-6,1,6,1,1,1,6,-1,-6,-6,1,-6]
private theorem k614_4 : ClosedSkeleton12 w614_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w614_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_4 28 (by decide +kernel))
private def w614_5 : List Int := [6,6,1,6,1,1,6,-1,-6,-6,1,-6]
private theorem k614_5 : ClosedSkeleton12 w614_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_6 : List Int := [-1,-6,-1,-6,-6,1,6,-1,-6,-6,1,-6]
private theorem k614_6 : ClosedSkeleton12 w614_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_6 28 (by decide +kernel))
private def w614_7 : List Int := [1,1,-6,-1,6,1,6,-1,-6,-6,1,-6]
private theorem k614_7 : ClosedSkeleton12 w614_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_8 : List Int := [1,1,6,6,-1,6,6,-1,-6,-6,1,-6]
private theorem k614_8 : ClosedSkeleton12 w614_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_9 : List Int := [-1,6,6,1,1,6,6,-1,-6,-6,1,-6]
private theorem k614_9 : ClosedSkeleton12 w614_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_10 : List Int := [-6,-6,-6,-6,1,6,6,-1,-6,-6,1,-6]
private theorem k614_10 : ClosedSkeleton12 w614_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_11 : List Int := [6,1,-6,-1,6,6,6,-1,-6,-6,1,-6]
private theorem k614_11 : ClosedSkeleton12 w614_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket614 : List (List Int) := [w614_0,w614_1,w614_2,w614_3,w614_4,w614_5,w614_6,w614_7,w614_8,w614_9,w614_10,w614_11]
private theorem cov614 : dfaShardWords suffix614 6 = bucket614 := by decide +kernel
theorem close614 (v : List Int) (hv : v ∈ dfaShardWords suffix614 6) : ClosedSkeleton12 v := by
  rw [cov614] at hv
  simp only [bucket614,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k614_0
  · exact hv.symm ▸ k614_1
  · exact hv.symm ▸ k614_2
  · exact hv.symm ▸ k614_3
  · exact hv.symm ▸ k614_4
  · exact hv.symm ▸ k614_5
  · exact hv.symm ▸ k614_6
  · exact hv.symm ▸ k614_7
  · exact hv.symm ▸ k614_8
  · exact hv.symm ▸ k614_9
  · exact hv.symm ▸ k614_10
  · exact hv.symm ▸ k614_11
#print axioms close614
end AK3.Cost13.Batch
