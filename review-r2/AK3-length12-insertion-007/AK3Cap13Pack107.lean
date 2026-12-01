import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix431 : List Int := [6,6,6,-1,6,1]
private def w431_0 : List Int := [1,6,6,-1,-1,-1,6,6,6,-1,6,1]
private theorem k431_0 : ClosedSkeleton12 w431_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_1 : List Int := [-1,-1,6,6,-1,-1,6,6,6,-1,6,1]
private theorem k431_1 : ClosedSkeleton12 w431_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_2 : List Int := [-6,-1,6,-1,-6,-1,6,6,6,-1,6,1]
private theorem k431_2 : ClosedSkeleton12 w431_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_3 : List Int := [1,-6,-6,-6,-6,-1,6,6,6,-1,6,1]
private theorem k431_3 : ClosedSkeleton12 w431_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_4 : List Int := [6,1,6,-1,6,-1,6,6,6,-1,6,1]
private theorem k431_4 : ClosedSkeleton12 w431_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_5 : List Int := [1,6,6,1,1,1,6,6,6,-1,6,1]
private theorem k431_5 : ClosedSkeleton12 w431_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w431_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_5 28 (by decide +kernel))
private def w431_6 : List Int := [-1,-1,6,6,1,1,6,6,6,-1,6,1]
private theorem k431_6 : ClosedSkeleton12 w431_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w431_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_6 28 (by decide +kernel))
private def w431_7 : List Int := [-6,-1,6,-1,-6,1,6,6,6,-1,6,1]
private theorem k431_7 : ClosedSkeleton12 w431_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_8 : List Int := [1,-6,-6,-6,-6,1,6,6,6,-1,6,1]
private theorem k431_8 : ClosedSkeleton12 w431_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w431_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_8 28 (by decide +kernel))
private def w431_9 : List Int := [6,1,6,-1,6,1,6,6,6,-1,6,1]
private theorem k431_9 : ClosedSkeleton12 w431_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w431_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w431_9 28 (by decide +kernel))
private def w431_10 : List Int := [6,1,-6,-6,-1,6,6,6,6,-1,6,1]
private theorem k431_10 : ClosedSkeleton12 w431_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_11 : List Int := [-1,6,-1,6,1,6,6,6,6,-1,6,1]
private theorem k431_11 : ClosedSkeleton12 w431_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w431_12 : List Int := [1,1,1,1,6,6,6,6,6,-1,6,1]
private theorem k431_12 : ClosedSkeleton12 w431_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket431 : List (List Int) := [w431_0,w431_1,w431_2,w431_3,w431_4,w431_5,w431_6,w431_7,w431_8,w431_9,w431_10,w431_11,w431_12]
private theorem cov431 : dfaShardWords suffix431 6 = bucket431 := by decide +kernel
theorem close431 (v : List Int) (hv : v ∈ dfaShardWords suffix431 6) : ClosedSkeleton12 v := by
  rw [cov431] at hv
  simp only [bucket431,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k431_0
  · exact hv.symm ▸ k431_1
  · exact hv.symm ▸ k431_2
  · exact hv.symm ▸ k431_3
  · exact hv.symm ▸ k431_4
  · exact hv.symm ▸ k431_5
  · exact hv.symm ▸ k431_6
  · exact hv.symm ▸ k431_7
  · exact hv.symm ▸ k431_8
  · exact hv.symm ▸ k431_9
  · exact hv.symm ▸ k431_10
  · exact hv.symm ▸ k431_11
  · exact hv.symm ▸ k431_12
#print axioms close431
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix432 : List Int := [1,1,1,1,6,1]
private def w432_0 : List Int := [-1,-1,-6,1,1,1,1,1,1,1,6,1]
private theorem k432_0 : ClosedSkeleton12 w432_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_1 : List Int := [1,1,1,1,-6,1,1,1,1,1,6,1]
private theorem k432_1 : ClosedSkeleton12 w432_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_2 : List Int := [-1,-6,-6,-6,-1,-6,1,1,1,1,6,1]
private theorem k432_2 : ClosedSkeleton12 w432_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_3 : List Int := [6,6,-1,6,-1,-6,1,1,1,1,6,1]
private theorem k432_3 : ClosedSkeleton12 w432_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w432_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_3 28 (by decide +kernel))
private def w432_4 : List Int := [-1,6,6,6,-1,-6,1,1,1,1,6,1]
private theorem k432_4 : ClosedSkeleton12 w432_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_5 : List Int := [-6,-1,6,1,1,-6,1,1,1,1,6,1]
private theorem k432_5 : ClosedSkeleton12 w432_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w432_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w432_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w432_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_5 28 (by decide +kernel))
private def w432_6 : List Int := [1,-6,-1,-6,-6,-6,1,1,1,1,6,1]
private theorem k432_6 : ClosedSkeleton12 w432_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_7 : List Int := [1,-6,1,-6,-6,-6,1,1,1,1,6,1]
private theorem k432_7 : ClosedSkeleton12 w432_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_8 : List Int := [1,6,-1,-1,-1,6,1,1,1,1,6,1]
private theorem k432_8 : ClosedSkeleton12 w432_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_9 : List Int := [-6,-6,1,6,-1,6,1,1,1,1,6,1]
private theorem k432_9 : ClosedSkeleton12 w432_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_10 : List Int := [1,6,1,1,1,6,1,1,1,1,6,1]
private theorem k432_10 : ClosedSkeleton12 w432_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_11 : List Int := [6,1,6,1,1,6,1,1,1,1,6,1]
private theorem k432_11 : ClosedSkeleton12 w432_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_12 : List Int := [-6,-6,-6,1,6,6,1,1,1,1,6,1]
private theorem k432_12 : ClosedSkeleton12 w432_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_12 28 (by decide +kernel))
private def w432_13 : List Int := [6,6,6,1,6,6,1,1,1,1,6,1]
private theorem k432_13 : ClosedSkeleton12 w432_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w432_14 : List Int := [1,-6,-1,6,6,6,1,1,1,1,6,1]
private theorem k432_14 : ClosedSkeleton12 w432_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w432_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w432_14 28 (by decide +kernel))
private def w432_15 : List Int := [1,-6,1,6,6,6,1,1,1,1,6,1]
private theorem k432_15 : ClosedSkeleton12 w432_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket432 : List (List Int) := [w432_0,w432_1,w432_2,w432_3,w432_4,w432_5,w432_6,w432_7,w432_8,w432_9,w432_10,w432_11,w432_12,w432_13,w432_14,w432_15]
private theorem cov432 : dfaShardWords suffix432 6 = bucket432 := by decide +kernel
theorem close432 (v : List Int) (hv : v ∈ dfaShardWords suffix432 6) : ClosedSkeleton12 v := by
  rw [cov432] at hv
  simp only [bucket432,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k432_0
  · exact hv.symm ▸ k432_1
  · exact hv.symm ▸ k432_2
  · exact hv.symm ▸ k432_3
  · exact hv.symm ▸ k432_4
  · exact hv.symm ▸ k432_5
  · exact hv.symm ▸ k432_6
  · exact hv.symm ▸ k432_7
  · exact hv.symm ▸ k432_8
  · exact hv.symm ▸ k432_9
  · exact hv.symm ▸ k432_10
  · exact hv.symm ▸ k432_11
  · exact hv.symm ▸ k432_12
  · exact hv.symm ▸ k432_13
  · exact hv.symm ▸ k432_14
  · exact hv.symm ▸ k432_15
#print axioms close432
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix433 : List Int := [-6,1,1,1,6,1]
private def w433_0 : List Int := [6,6,-1,-6,-6,-1,-6,1,1,1,6,1]
private theorem k433_0 : ClosedSkeleton12 w433_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w433_1 : List Int := [-6,1,1,6,1,1,-6,1,1,1,6,1]
private theorem k433_1 : ClosedSkeleton12 w433_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w433_2 : List Int := [6,-1,-6,1,-6,1,-6,1,1,1,6,1]
private theorem k433_2 : ClosedSkeleton12 w433_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w433_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w433_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w433_2 28 (by decide +kernel))
private def w433_3 : List Int := [6,-1,6,1,-6,1,-6,1,1,1,6,1]
private theorem k433_3 : ClosedSkeleton12 w433_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w433_4 : List Int := [-1,-6,-1,-1,6,1,-6,1,1,1,6,1]
private theorem k433_4 : ClosedSkeleton12 w433_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w433_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w433_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w433_4 28 (by decide +kernel))
private def w433_5 : List Int := [6,1,-6,-6,-1,-6,-6,1,1,1,6,1]
private theorem k433_5 : ClosedSkeleton12 w433_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w433_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w433_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w433_5 28 (by decide +kernel))
private def w433_6 : List Int := [-1,6,-1,6,1,-6,-6,1,1,1,6,1]
private theorem k433_6 : ClosedSkeleton12 w433_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w433_7 : List Int := [1,6,6,-1,-6,-6,-6,1,1,1,6,1]
private theorem k433_7 : ClosedSkeleton12 w433_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w433_8 : List Int := [1,6,6,1,-6,-6,-6,1,1,1,6,1]
private theorem k433_8 : ClosedSkeleton12 w433_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket433 : List (List Int) := [w433_0,w433_1,w433_2,w433_3,w433_4,w433_5,w433_6,w433_7,w433_8]
private theorem cov433 : dfaShardWords suffix433 6 = bucket433 := by decide +kernel
theorem close433 (v : List Int) (hv : v ∈ dfaShardWords suffix433 6) : ClosedSkeleton12 v := by
  rw [cov433] at hv
  simp only [bucket433,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k433_0
  · exact hv.symm ▸ k433_1
  · exact hv.symm ▸ k433_2
  · exact hv.symm ▸ k433_3
  · exact hv.symm ▸ k433_4
  · exact hv.symm ▸ k433_5
  · exact hv.symm ▸ k433_6
  · exact hv.symm ▸ k433_7
  · exact hv.symm ▸ k433_8
#print axioms close433
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix434 : List Int := [6,1,1,1,6,1]
private def w434_0 : List Int := [1,-6,-6,-1,-1,-1,6,1,1,1,6,1]
private theorem k434_0 : ClosedSkeleton12 w434_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_1 : List Int := [-6,1,-6,1,-6,-1,6,1,1,1,6,1]
private theorem k434_1 : ClosedSkeleton12 w434_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_2 : List Int := [-6,-6,1,-6,-6,-1,6,1,1,1,6,1]
private theorem k434_2 : ClosedSkeleton12 w434_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_3 : List Int := [6,-1,-6,-1,6,-1,6,1,1,1,6,1]
private theorem k434_3 : ClosedSkeleton12 w434_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 28 (by decide +kernel))
private def w434_4 : List Int := [6,-1,6,-1,6,-1,6,1,1,1,6,1]
private theorem k434_4 : ClosedSkeleton12 w434_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_5 : List Int := [1,-6,-6,1,1,1,6,1,1,1,6,1]
private theorem k434_5 : ClosedSkeleton12 w434_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_5 28 (by decide +kernel))
private def w434_6 : List Int := [6,-1,-1,6,1,1,6,1,1,1,6,1]
private theorem k434_6 : ClosedSkeleton12 w434_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_7 : List Int := [-6,1,-6,-1,-6,1,6,1,1,1,6,1]
private theorem k434_7 : ClosedSkeleton12 w434_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_8 : List Int := [6,1,-6,1,-6,1,6,1,1,1,6,1]
private theorem k434_8 : ClosedSkeleton12 w434_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_9 : List Int := [-6,-1,-6,-1,6,1,6,1,1,1,6,1]
private theorem k434_9 : ClosedSkeleton12 w434_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_10 : List Int := [-1,6,1,1,6,1,6,1,1,1,6,1]
private theorem k434_10 : ClosedSkeleton12 w434_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_11 : List Int := [-6,-6,-6,-1,-1,6,6,1,1,1,6,1]
private theorem k434_11 : ClosedSkeleton12 w434_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_11 28 (by decide +kernel))
private def w434_12 : List Int := [6,6,6,-1,-1,6,6,1,1,1,6,1]
private theorem k434_12 : ClosedSkeleton12 w434_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_12 28 (by decide +kernel))
private def w434_13 : List Int := [-6,-1,-6,-6,-1,6,6,1,1,1,6,1]
private theorem k434_13 : ClosedSkeleton12 w434_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_14 : List Int := [-1,-6,1,6,1,6,6,1,1,1,6,1]
private theorem k434_14 : ClosedSkeleton12 w434_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_15 : List Int := [1,6,6,-1,6,6,6,1,1,1,6,1]
private theorem k434_15 : ClosedSkeleton12 w434_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_15 28 (by decide +kernel))
private def w434_16 : List Int := [1,6,6,1,6,6,6,1,1,1,6,1]
private theorem k434_16 : ClosedSkeleton12 w434_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_17 : List Int := [-1,-1,6,6,6,6,6,1,1,1,6,1]
private theorem k434_17 : ClosedSkeleton12 w434_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket434 : List (List Int) := [w434_0,w434_1,w434_2,w434_3,w434_4,w434_5,w434_6,w434_7,w434_8,w434_9,w434_10,w434_11,w434_12,w434_13,w434_14,w434_15,w434_16,w434_17]
private theorem cov434 : dfaShardWords suffix434 6 = bucket434 := by decide +kernel
theorem close434 (v : List Int) (hv : v ∈ dfaShardWords suffix434 6) : ClosedSkeleton12 v := by
  rw [cov434] at hv
  simp only [bucket434,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k434_0
  · exact hv.symm ▸ k434_1
  · exact hv.symm ▸ k434_2
  · exact hv.symm ▸ k434_3
  · exact hv.symm ▸ k434_4
  · exact hv.symm ▸ k434_5
  · exact hv.symm ▸ k434_6
  · exact hv.symm ▸ k434_7
  · exact hv.symm ▸ k434_8
  · exact hv.symm ▸ k434_9
  · exact hv.symm ▸ k434_10
  · exact hv.symm ▸ k434_11
  · exact hv.symm ▸ k434_12
  · exact hv.symm ▸ k434_13
  · exact hv.symm ▸ k434_14
  · exact hv.symm ▸ k434_15
  · exact hv.symm ▸ k434_16
  · exact hv.symm ▸ k434_17
#print axioms close434
end AK3.Cost13.Batch
