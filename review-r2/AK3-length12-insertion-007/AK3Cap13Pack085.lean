import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix343 : List Int := [-6,-1,6,-1,-6,1]
private def w343_0 : List Int := [6,-1,-6,-1,-1,-1,-6,-1,6,-1,-6,1]
private theorem k343_0 : ClosedSkeleton12 w343_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_1 : List Int := [6,-1,6,-1,-1,-1,-6,-1,6,-1,-6,1]
private theorem k343_1 : ClosedSkeleton12 w343_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,-1,6,-1,-6,1]
private theorem k343_2 : ClosedSkeleton12 w343_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_3 : List Int := [-6,1,1,1,-6,-1,-6,-1,6,-1,-6,1]
private theorem k343_3 : ClosedSkeleton12 w343_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_4 : List Int := [1,1,-6,1,-6,-1,-6,-1,6,-1,-6,1]
private theorem k343_4 : ClosedSkeleton12 w343_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_5 : List Int := [-1,-6,1,6,6,-1,-6,-1,6,-1,-6,1]
private theorem k343_5 : ClosedSkeleton12 w343_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_6 : List Int := [6,-1,-6,1,1,1,-6,-1,6,-1,-6,1]
private theorem k343_6 : ClosedSkeleton12 w343_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_7 : List Int := [6,-1,6,1,1,1,-6,-1,6,-1,-6,1]
private theorem k343_7 : ClosedSkeleton12 w343_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_8 : List Int := [-1,-1,-1,6,1,1,-6,-1,6,-1,-6,1]
private theorem k343_8 : ClosedSkeleton12 w343_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_9 : List Int := [1,1,1,6,1,1,-6,-1,6,-1,-6,1]
private theorem k343_9 : ClosedSkeleton12 w343_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w343_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w343_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w343_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w343_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w343_9 28 (by decide +kernel))
private def w343_10 : List Int := [-1,-1,6,1,-6,1,-6,-1,6,-1,-6,1]
private theorem k343_10 : ClosedSkeleton12 w343_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_11 : List Int := [6,1,-6,-6,-6,1,-6,-1,6,-1,-6,1]
private theorem k343_11 : ClosedSkeleton12 w343_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_12 : List Int := [1,6,1,6,6,1,-6,-1,6,-1,-6,1]
private theorem k343_12 : ClosedSkeleton12 w343_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_13 : List Int := [6,1,6,6,6,1,-6,-1,6,-1,-6,1]
private theorem k343_13 : ClosedSkeleton12 w343_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_14 : List Int := [6,6,6,6,-1,-6,-6,-1,6,-1,-6,1]
private theorem k343_14 : ClosedSkeleton12 w343_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w343_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,-1,6,-1,-6,1]
private theorem k343_15 : ClosedSkeleton12 w343_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket343 : List (List Int) := [w343_0,w343_1,w343_2,w343_3,w343_4,w343_5,w343_6,w343_7,w343_8,w343_9,w343_10,w343_11,w343_12,w343_13,w343_14,w343_15]
private theorem cov343 : dfaShardWords suffix343 6 = bucket343 := by decide +kernel
theorem close343 (v : List Int) (hv : v ∈ dfaShardWords suffix343 6) : ClosedSkeleton12 v := by
  rw [cov343] at hv
  simp only [bucket343,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k343_0
  · exact hv.symm ▸ k343_1
  · exact hv.symm ▸ k343_2
  · exact hv.symm ▸ k343_3
  · exact hv.symm ▸ k343_4
  · exact hv.symm ▸ k343_5
  · exact hv.symm ▸ k343_6
  · exact hv.symm ▸ k343_7
  · exact hv.symm ▸ k343_8
  · exact hv.symm ▸ k343_9
  · exact hv.symm ▸ k343_10
  · exact hv.symm ▸ k343_11
  · exact hv.symm ▸ k343_12
  · exact hv.symm ▸ k343_13
  · exact hv.symm ▸ k343_14
  · exact hv.symm ▸ k343_15
#print axioms close343
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix344 : List Int := [6,-1,6,-1,-6,1]
private def w344_0 : List Int := [6,-1,-6,-1,-1,-1,6,-1,6,-1,-6,1]
private theorem k344_0 : ClosedSkeleton12 w344_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_1 : List Int := [6,-1,6,-1,-1,-1,6,-1,6,-1,-6,1]
private theorem k344_1 : ClosedSkeleton12 w344_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_2 : List Int := [-6,-1,-1,-1,-6,-1,6,-1,6,-1,-6,1]
private theorem k344_2 : ClosedSkeleton12 w344_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_3 : List Int := [-6,1,1,1,-6,-1,6,-1,6,-1,-6,1]
private theorem k344_3 : ClosedSkeleton12 w344_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_4 : List Int := [1,1,-6,1,-6,-1,6,-1,6,-1,-6,1]
private theorem k344_4 : ClosedSkeleton12 w344_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_5 : List Int := [-1,-6,1,6,6,-1,6,-1,6,-1,-6,1]
private theorem k344_5 : ClosedSkeleton12 w344_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_6 : List Int := [6,-1,-6,1,1,1,6,-1,6,-1,-6,1]
private theorem k344_6 : ClosedSkeleton12 w344_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_7 : List Int := [6,-1,6,1,1,1,6,-1,6,-1,-6,1]
private theorem k344_7 : ClosedSkeleton12 w344_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w344_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_7 28 (by decide +kernel))
private def w344_8 : List Int := [-1,-1,-1,6,1,1,6,-1,6,-1,-6,1]
private theorem k344_8 : ClosedSkeleton12 w344_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_9 : List Int := [1,1,1,6,1,1,6,-1,6,-1,-6,1]
private theorem k344_9 : ClosedSkeleton12 w344_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_9 28 (by decide +kernel))
private def w344_10 : List Int := [-1,-1,6,1,-6,1,6,-1,6,-1,-6,1]
private theorem k344_10 : ClosedSkeleton12 w344_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_11 : List Int := [6,1,-6,-6,-6,1,6,-1,6,-1,-6,1]
private theorem k344_11 : ClosedSkeleton12 w344_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_12 : List Int := [1,6,1,6,6,1,6,-1,6,-1,-6,1]
private theorem k344_12 : ClosedSkeleton12 w344_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_13 : List Int := [6,1,6,6,6,1,6,-1,6,-1,-6,1]
private theorem k344_13 : ClosedSkeleton12 w344_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_14 : List Int := [6,6,6,6,-1,6,6,-1,6,-1,-6,1]
private theorem k344_14 : ClosedSkeleton12 w344_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_15 : List Int := [-6,-6,-1,6,6,6,6,-1,6,-1,-6,1]
private theorem k344_15 : ClosedSkeleton12 w344_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket344 : List (List Int) := [w344_0,w344_1,w344_2,w344_3,w344_4,w344_5,w344_6,w344_7,w344_8,w344_9,w344_10,w344_11,w344_12,w344_13,w344_14,w344_15]
private theorem cov344 : dfaShardWords suffix344 6 = bucket344 := by decide +kernel
theorem close344 (v : List Int) (hv : v ∈ dfaShardWords suffix344 6) : ClosedSkeleton12 v := by
  rw [cov344] at hv
  simp only [bucket344,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k344_0
  · exact hv.symm ▸ k344_1
  · exact hv.symm ▸ k344_2
  · exact hv.symm ▸ k344_3
  · exact hv.symm ▸ k344_4
  · exact hv.symm ▸ k344_5
  · exact hv.symm ▸ k344_6
  · exact hv.symm ▸ k344_7
  · exact hv.symm ▸ k344_8
  · exact hv.symm ▸ k344_9
  · exact hv.symm ▸ k344_10
  · exact hv.symm ▸ k344_11
  · exact hv.symm ▸ k344_12
  · exact hv.symm ▸ k344_13
  · exact hv.symm ▸ k344_14
  · exact hv.symm ▸ k344_15
#print axioms close344
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix345 : List Int := [1,1,6,-1,-6,1]
private def w345_0 : List Int := [6,6,6,6,1,1,1,1,6,-1,-6,1]
private theorem k345_0 : ClosedSkeleton12 w345_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w345_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_0 28 (by decide +kernel))
private def w345_1 : List Int := [1,6,-1,-1,-6,1,1,1,6,-1,-6,1]
private theorem k345_1 : ClosedSkeleton12 w345_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_2 : List Int := [-6,1,-6,1,6,1,1,1,6,-1,-6,1]
private theorem k345_2 : ClosedSkeleton12 w345_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_3 : List Int := [6,-1,-1,-1,-1,-6,1,1,6,-1,-6,1]
private theorem k345_3 : ClosedSkeleton12 w345_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_4 : List Int := [-1,-6,1,-6,-1,-6,1,1,6,-1,-6,1]
private theorem k345_4 : ClosedSkeleton12 w345_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_5 : List Int := [1,6,1,-6,1,-6,1,1,6,-1,-6,1]
private theorem k345_5 : ClosedSkeleton12 w345_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_6 : List Int := [-6,-6,1,1,-6,-6,1,1,6,-1,-6,1]
private theorem k345_6 : ClosedSkeleton12 w345_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_7 : List Int := [6,1,1,-6,-6,-6,1,1,6,-1,-6,1]
private theorem k345_7 : ClosedSkeleton12 w345_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_8 : List Int := [6,-1,-1,-1,-1,6,1,1,6,-1,-6,1]
private theorem k345_8 : ClosedSkeleton12 w345_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 28 (by decide +kernel))
private def w345_9 : List Int := [-1,-6,1,-6,-1,6,1,1,6,-1,-6,1]
private theorem k345_9 : ClosedSkeleton12 w345_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_9 28 (by decide +kernel))
private def w345_10 : List Int := [1,6,1,-6,1,6,1,1,6,-1,-6,1]
private theorem k345_10 : ClosedSkeleton12 w345_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_11 : List Int := [-6,-6,1,1,6,6,1,1,6,-1,-6,1]
private theorem k345_11 : ClosedSkeleton12 w345_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_12 : List Int := [6,1,1,6,6,6,1,1,6,-1,-6,1]
private theorem k345_12 : ClosedSkeleton12 w345_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w345_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 28 (by decide +kernel))
def bucket345 : List (List Int) := [w345_0,w345_1,w345_2,w345_3,w345_4,w345_5,w345_6,w345_7,w345_8,w345_9,w345_10,w345_11,w345_12]
private theorem cov345 : dfaShardWords suffix345 6 = bucket345 := by decide +kernel
theorem close345 (v : List Int) (hv : v ∈ dfaShardWords suffix345 6) : ClosedSkeleton12 v := by
  rw [cov345] at hv
  simp only [bucket345,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k345_0
  · exact hv.symm ▸ k345_1
  · exact hv.symm ▸ k345_2
  · exact hv.symm ▸ k345_3
  · exact hv.symm ▸ k345_4
  · exact hv.symm ▸ k345_5
  · exact hv.symm ▸ k345_6
  · exact hv.symm ▸ k345_7
  · exact hv.symm ▸ k345_8
  · exact hv.symm ▸ k345_9
  · exact hv.symm ▸ k345_10
  · exact hv.symm ▸ k345_11
  · exact hv.symm ▸ k345_12
#print axioms close345
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix346 : List Int := [-6,1,6,-1,-6,1]
private def w346_0 : List Int := [-6,1,-6,-6,-6,-1,-6,1,6,-1,-6,1]
private theorem k346_0 : ClosedSkeleton12 w346_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_1 : List Int := [-6,1,6,6,6,-1,-6,1,6,-1,-6,1]
private theorem k346_1 : ClosedSkeleton12 w346_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w346_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w346_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w346_1 28 (by decide +kernel))
private def w346_2 : List Int := [-1,-6,1,1,1,1,-6,1,6,-1,-6,1]
private theorem k346_2 : ClosedSkeleton12 w346_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_3 : List Int := [-6,-6,-6,-1,-6,1,-6,1,6,-1,-6,1]
private theorem k346_3 : ClosedSkeleton12 w346_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_4 : List Int := [6,6,6,-1,-6,1,-6,1,6,-1,-6,1]
private theorem k346_4 : ClosedSkeleton12 w346_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_5 : List Int := [-6,-1,-6,-6,-6,1,-6,1,6,-1,-6,1]
private theorem k346_5 : ClosedSkeleton12 w346_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_6 : List Int := [-6,-1,6,6,6,1,-6,1,6,-1,-6,1]
private theorem k346_6 : ClosedSkeleton12 w346_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_7 : List Int := [-6,1,1,6,1,-6,-6,1,6,-1,-6,1]
private theorem k346_7 : ClosedSkeleton12 w346_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_8 : List Int := [6,-1,-6,1,-6,-6,-6,1,6,-1,-6,1]
private theorem k346_8 : ClosedSkeleton12 w346_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_9 : List Int := [6,-1,6,1,-6,-6,-6,1,6,-1,-6,1]
private theorem k346_9 : ClosedSkeleton12 w346_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w346_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 28 (by decide +kernel))
def bucket346 : List (List Int) := [w346_0,w346_1,w346_2,w346_3,w346_4,w346_5,w346_6,w346_7,w346_8,w346_9]
private theorem cov346 : dfaShardWords suffix346 6 = bucket346 := by decide +kernel
theorem close346 (v : List Int) (hv : v ∈ dfaShardWords suffix346 6) : ClosedSkeleton12 v := by
  rw [cov346] at hv
  simp only [bucket346,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k346_0
  · exact hv.symm ▸ k346_1
  · exact hv.symm ▸ k346_2
  · exact hv.symm ▸ k346_3
  · exact hv.symm ▸ k346_4
  · exact hv.symm ▸ k346_5
  · exact hv.symm ▸ k346_6
  · exact hv.symm ▸ k346_7
  · exact hv.symm ▸ k346_8
  · exact hv.symm ▸ k346_9
#print axioms close346
end AK3.Cost13.Batch
