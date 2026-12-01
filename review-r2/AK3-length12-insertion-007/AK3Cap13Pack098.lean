import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix395 : List Int := [6,6,1,-6,-6,1]
private def w395_0 : List Int := [-1,-6,-6,-6,1,1,6,6,1,-6,-6,1]
private theorem k395_0 : ClosedSkeleton12 w395_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_1 : List Int := [6,6,-1,6,1,1,6,6,1,-6,-6,1]
private theorem k395_1 : ClosedSkeleton12 w395_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_2 : List Int := [-1,6,6,6,1,1,6,6,1,-6,-6,1]
private theorem k395_2 : ClosedSkeleton12 w395_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_3 : List Int := [6,-1,-1,-1,-6,1,6,6,1,-6,-6,1]
private theorem k395_3 : ClosedSkeleton12 w395_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_3 28 (by decide +kernel))
private def w395_4 : List Int := [6,1,1,1,-6,1,6,6,1,-6,-6,1]
private theorem k395_4 : ClosedSkeleton12 w395_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w395_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_4 28 (by decide +kernel))
private def w395_5 : List Int := [-1,-6,1,-6,-6,1,6,6,1,-6,-6,1]
private theorem k395_5 : ClosedSkeleton12 w395_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_6 : List Int := [-6,-1,-1,-1,6,1,6,6,1,-6,-6,1]
private theorem k395_6 : ClosedSkeleton12 w395_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_7 : List Int := [-6,1,1,1,6,1,6,6,1,-6,-6,1]
private theorem k395_7 : ClosedSkeleton12 w395_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_8 : List Int := [1,1,-6,1,6,1,6,6,1,-6,-6,1]
private theorem k395_8 : ClosedSkeleton12 w395_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_9 : List Int := [1,6,6,-1,-1,6,6,6,1,-6,-6,1]
private theorem k395_9 : ClosedSkeleton12 w395_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_10 : List Int := [-1,-1,6,6,-1,6,6,6,1,-6,-6,1]
private theorem k395_10 : ClosedSkeleton12 w395_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_11 : List Int := [1,6,6,1,1,6,6,6,1,-6,-6,1]
private theorem k395_11 : ClosedSkeleton12 w395_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w395_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w395_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w395_11 28 (by decide +kernel))
private def w395_12 : List Int := [-1,-1,6,6,1,6,6,6,1,-6,-6,1]
private theorem k395_12 : ClosedSkeleton12 w395_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w395_13 : List Int := [6,1,6,-1,6,6,6,6,1,-6,-6,1]
private theorem k395_13 : ClosedSkeleton12 w395_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket395 : List (List Int) := [w395_0,w395_1,w395_2,w395_3,w395_4,w395_5,w395_6,w395_7,w395_8,w395_9,w395_10,w395_11,w395_12,w395_13]
private theorem cov395 : dfaShardWords suffix395 6 = bucket395 := by decide +kernel
theorem close395 (v : List Int) (hv : v ∈ dfaShardWords suffix395 6) : ClosedSkeleton12 v := by
  rw [cov395] at hv
  simp only [bucket395,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k395_0
  · exact hv.symm ▸ k395_1
  · exact hv.symm ▸ k395_2
  · exact hv.symm ▸ k395_3
  · exact hv.symm ▸ k395_4
  · exact hv.symm ▸ k395_5
  · exact hv.symm ▸ k395_6
  · exact hv.symm ▸ k395_7
  · exact hv.symm ▸ k395_8
  · exact hv.symm ▸ k395_9
  · exact hv.symm ▸ k395_10
  · exact hv.symm ▸ k395_11
  · exact hv.symm ▸ k395_12
  · exact hv.symm ▸ k395_13
#print axioms close395
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix396 : List Int := [-1,-1,-6,-6,-6,1]
private def w396_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-1,-6,-6,-6,1]
private theorem k396_0 : ClosedSkeleton12 w396_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_1 : List Int := [6,6,6,-1,-1,-1,-1,-1,-6,-6,-6,1]
private theorem k396_1 : ClosedSkeleton12 w396_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-1,-6,-6,-6,1]
private theorem k396_2 : ClosedSkeleton12 w396_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 28 (by decide +kernel))
private def w396_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_3 : ClosedSkeleton12 w396_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_4 : List Int := [1,6,6,-1,6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_4 : ClosedSkeleton12 w396_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_5 : List Int := [1,6,6,1,6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_5 : ClosedSkeleton12 w396_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_6 : List Int := [-1,-1,6,6,6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_6 : ClosedSkeleton12 w396_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_7 : ClosedSkeleton12 w396_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w396_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_7 28 (by decide +kernel))
private def w396_8 : List Int := [6,-1,6,-1,-1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_8 : ClosedSkeleton12 w396_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_9 : ClosedSkeleton12 w396_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_10 : List Int := [-6,-6,-1,6,1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_10 : ClosedSkeleton12 w396_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-1,-6,-6,-6,1]
private theorem k396_11 : ClosedSkeleton12 w396_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_12 : List Int := [-6,1,1,1,-6,-6,-1,-1,-6,-6,-6,1]
private theorem k396_12 : ClosedSkeleton12 w396_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w396_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_12 28 (by decide +kernel))
private def w396_13 : List Int := [1,1,-6,1,-6,-6,-1,-1,-6,-6,-6,1]
private theorem k396_13 : ClosedSkeleton12 w396_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_13 28 (by decide +kernel))
private def w396_14 : List Int := [6,-1,-1,-1,6,6,-1,-1,-6,-6,-6,1]
private theorem k396_14 : ClosedSkeleton12 w396_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_15 : List Int := [6,1,1,1,6,6,-1,-1,-6,-6,-6,1]
private theorem k396_15 : ClosedSkeleton12 w396_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_15 28 (by decide +kernel))
def bucket396 : List (List Int) := [w396_0,w396_1,w396_2,w396_3,w396_4,w396_5,w396_6,w396_7,w396_8,w396_9,w396_10,w396_11,w396_12,w396_13,w396_14,w396_15]
private theorem cov396 : dfaShardWords suffix396 6 = bucket396 := by decide +kernel
theorem close396 (v : List Int) (hv : v ∈ dfaShardWords suffix396 6) : ClosedSkeleton12 v := by
  rw [cov396] at hv
  simp only [bucket396,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k396_0
  · exact hv.symm ▸ k396_1
  · exact hv.symm ▸ k396_2
  · exact hv.symm ▸ k396_3
  · exact hv.symm ▸ k396_4
  · exact hv.symm ▸ k396_5
  · exact hv.symm ▸ k396_6
  · exact hv.symm ▸ k396_7
  · exact hv.symm ▸ k396_8
  · exact hv.symm ▸ k396_9
  · exact hv.symm ▸ k396_10
  · exact hv.symm ▸ k396_11
  · exact hv.symm ▸ k396_12
  · exact hv.symm ▸ k396_13
  · exact hv.symm ▸ k396_14
  · exact hv.symm ▸ k396_15
#print axioms close396
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix397 : List Int := [-6,-1,-6,-6,-6,1]
private def w397_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-1,-6,-6,-6,1]
private theorem k397_0 : ClosedSkeleton12 w397_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_1 : ClosedSkeleton12 w397_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_2 : ClosedSkeleton12 w397_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_3 : List Int := [-1,6,-1,-1,6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_3 : ClosedSkeleton12 w397_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_4 : List Int := [-6,-1,-6,1,6,-1,-6,-1,-6,-6,-6,1]
private theorem k397_4 : ClosedSkeleton12 w397_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_5 : List Int := [-1,-6,-6,1,1,1,-6,-1,-6,-6,-6,1]
private theorem k397_5 : ClosedSkeleton12 w397_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_6 : List Int := [1,6,1,1,-6,1,-6,-1,-6,-6,-6,1]
private theorem k397_6 : ClosedSkeleton12 w397_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_7 : List Int := [6,1,6,1,-6,1,-6,-1,-6,-6,-6,1]
private theorem k397_7 : ClosedSkeleton12 w397_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_8 : List Int := [-6,1,-6,-1,6,1,-6,-1,-6,-6,-6,1]
private theorem k397_8 : ClosedSkeleton12 w397_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_9 : List Int := [6,1,-6,1,6,1,-6,-1,-6,-6,-6,1]
private theorem k397_9 : ClosedSkeleton12 w397_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-1,-6,-6,-6,1]
private theorem k397_10 : ClosedSkeleton12 w397_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w397_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-1,-6,-6,-6,1]
private theorem k397_11 : ClosedSkeleton12 w397_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket397 : List (List Int) := [w397_0,w397_1,w397_2,w397_3,w397_4,w397_5,w397_6,w397_7,w397_8,w397_9,w397_10,w397_11]
private theorem cov397 : dfaShardWords suffix397 6 = bucket397 := by decide +kernel
theorem close397 (v : List Int) (hv : v ∈ dfaShardWords suffix397 6) : ClosedSkeleton12 v := by
  rw [cov397] at hv
  simp only [bucket397,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k397_0
  · exact hv.symm ▸ k397_1
  · exact hv.symm ▸ k397_2
  · exact hv.symm ▸ k397_3
  · exact hv.symm ▸ k397_4
  · exact hv.symm ▸ k397_5
  · exact hv.symm ▸ k397_6
  · exact hv.symm ▸ k397_7
  · exact hv.symm ▸ k397_8
  · exact hv.symm ▸ k397_9
  · exact hv.symm ▸ k397_10
  · exact hv.symm ▸ k397_11
#print axioms close397
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix398 : List Int := [6,-1,-6,-6,-6,1]
private def w398_0 : List Int := [6,6,-1,-1,-1,-1,6,-1,-6,-6,-6,1]
private theorem k398_0 : ClosedSkeleton12 w398_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_1 : List Int := [-1,6,6,-1,-1,-1,6,-1,-6,-6,-6,1]
private theorem k398_1 : ClosedSkeleton12 w398_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_2 : List Int := [-6,-1,6,1,-6,-1,6,-1,-6,-6,-6,1]
private theorem k398_2 : ClosedSkeleton12 w398_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_3 : List Int := [6,-1,-6,1,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_3 : ClosedSkeleton12 w398_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_4 : List Int := [6,-1,6,1,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_4 : ClosedSkeleton12 w398_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_5 : List Int := [-1,-1,-1,6,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_5 : ClosedSkeleton12 w398_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w398_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 28 (by decide +kernel))
private def w398_6 : List Int := [1,1,1,6,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_6 : ClosedSkeleton12 w398_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_7 : List Int := [-1,6,6,1,1,1,6,-1,-6,-6,-6,1]
private theorem k398_7 : ClosedSkeleton12 w398_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_8 : List Int := [-6,-6,-6,-6,1,1,6,-1,-6,-6,-6,1]
private theorem k398_8 : ClosedSkeleton12 w398_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_9 : List Int := [-6,1,6,-1,-6,1,6,-1,-6,-6,-6,1]
private theorem k398_9 : ClosedSkeleton12 w398_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_10 : List Int := [-6,1,6,1,-6,1,6,-1,-6,-6,-6,1]
private theorem k398_10 : ClosedSkeleton12 w398_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_11 : List Int := [6,1,-6,-1,6,1,6,-1,-6,-6,-6,1]
private theorem k398_11 : ClosedSkeleton12 w398_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_12 : List Int := [-1,6,1,-6,-1,6,6,-1,-6,-6,-6,1]
private theorem k398_12 : ClosedSkeleton12 w398_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_13 : List Int := [-1,6,1,6,-1,6,6,-1,-6,-6,-6,1]
private theorem k398_13 : ClosedSkeleton12 w398_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_14 : List Int := [1,6,-1,-6,1,6,6,-1,-6,-6,-6,1]
private theorem k398_14 : ClosedSkeleton12 w398_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w398_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w398_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w398_14 28 (by decide +kernel))
private def w398_15 : List Int := [-1,-1,-1,-1,6,6,6,-1,-6,-6,-6,1]
private theorem k398_15 : ClosedSkeleton12 w398_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_16 : List Int := [-6,1,1,6,6,6,6,-1,-6,-6,-6,1]
private theorem k398_16 : ClosedSkeleton12 w398_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket398 : List (List Int) := [w398_0,w398_1,w398_2,w398_3,w398_4,w398_5,w398_6,w398_7,w398_8,w398_9,w398_10,w398_11,w398_12,w398_13,w398_14,w398_15,w398_16]
private theorem cov398 : dfaShardWords suffix398 6 = bucket398 := by decide +kernel
theorem close398 (v : List Int) (hv : v ∈ dfaShardWords suffix398 6) : ClosedSkeleton12 v := by
  rw [cov398] at hv
  simp only [bucket398,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k398_0
  · exact hv.symm ▸ k398_1
  · exact hv.symm ▸ k398_2
  · exact hv.symm ▸ k398_3
  · exact hv.symm ▸ k398_4
  · exact hv.symm ▸ k398_5
  · exact hv.symm ▸ k398_6
  · exact hv.symm ▸ k398_7
  · exact hv.symm ▸ k398_8
  · exact hv.symm ▸ k398_9
  · exact hv.symm ▸ k398_10
  · exact hv.symm ▸ k398_11
  · exact hv.symm ▸ k398_12
  · exact hv.symm ▸ k398_13
  · exact hv.symm ▸ k398_14
  · exact hv.symm ▸ k398_15
  · exact hv.symm ▸ k398_16
#print axioms close398
end AK3.Cost13.Batch
