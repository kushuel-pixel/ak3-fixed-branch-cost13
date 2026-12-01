import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix455 : List Int := [6,1,6,1,6,1]
private def w455_0 : List Int := [-1,6,-1,-1,-1,-1,6,1,6,1,6,1]
private theorem k455_0 : ClosedSkeleton12 w455_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_1 : List Int := [-6,-6,-6,-1,6,-1,6,1,6,1,6,1]
private theorem k455_1 : ClosedSkeleton12 w455_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_2 : List Int := [6,6,6,-1,6,-1,6,1,6,1,6,1]
private theorem k455_2 : ClosedSkeleton12 w455_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w455_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 28 (by decide +kernel))
private def w455_3 : List Int := [6,6,-1,-6,1,1,6,1,6,1,6,1]
private theorem k455_3 : ClosedSkeleton12 w455_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_3 28 (by decide +kernel))
private def w455_4 : List Int := [1,1,6,1,-6,1,6,1,6,1,6,1]
private theorem k455_4 : ClosedSkeleton12 w455_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_5 : List Int := [-1,6,1,-6,-6,1,6,1,6,1,6,1]
private theorem k455_5 : ClosedSkeleton12 w455_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_6 : List Int := [1,1,6,1,6,1,6,1,6,1,6,1]
private theorem k455_6 : ClosedSkeleton12 w455_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w455_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_6 28 (by decide +kernel))
private def w455_7 : List Int := [-1,6,1,6,6,1,6,1,6,1,6,1]
private theorem k455_7 : ClosedSkeleton12 w455_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_8 : List Int := [-6,-1,-1,-6,-1,6,6,1,6,1,6,1]
private theorem k455_8 : ClosedSkeleton12 w455_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_9 : List Int := [6,-1,-1,-6,1,6,6,1,6,1,6,1]
private theorem k455_9 : ClosedSkeleton12 w455_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_10 : List Int := [1,6,1,1,6,6,6,1,6,1,6,1]
private theorem k455_10 : ClosedSkeleton12 w455_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_10 28 (by decide +kernel))
private def w455_11 : List Int := [6,1,6,1,6,6,6,1,6,1,6,1]
private theorem k455_11 : ClosedSkeleton12 w455_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket455 : List (List Int) := [w455_0,w455_1,w455_2,w455_3,w455_4,w455_5,w455_6,w455_7,w455_8,w455_9,w455_10,w455_11]
private theorem cov455 : dfaShardWords suffix455 6 = bucket455 := by decide +kernel
theorem close455 (v : List Int) (hv : v ∈ dfaShardWords suffix455 6) : ClosedSkeleton12 v := by
  rw [cov455] at hv
  simp only [bucket455,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k455_0
  · exact hv.symm ▸ k455_1
  · exact hv.symm ▸ k455_2
  · exact hv.symm ▸ k455_3
  · exact hv.symm ▸ k455_4
  · exact hv.symm ▸ k455_5
  · exact hv.symm ▸ k455_6
  · exact hv.symm ▸ k455_7
  · exact hv.symm ▸ k455_8
  · exact hv.symm ▸ k455_9
  · exact hv.symm ▸ k455_10
  · exact hv.symm ▸ k455_11
#print axioms close455
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix456 : List Int := [-1,6,6,1,6,1]
private def w456_0 : List Int := [1,-6,-1,6,-1,-1,-1,6,6,1,6,1]
private theorem k456_0 : ClosedSkeleton12 w456_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_1 : List Int := [1,-6,1,6,-1,-1,-1,6,6,1,6,1]
private theorem k456_1 : ClosedSkeleton12 w456_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_2 : List Int := [-1,6,6,1,6,-1,-1,6,6,1,6,1]
private theorem k456_2 : ClosedSkeleton12 w456_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w456_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w456_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w456_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w456_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w456_2 28 (by decide +kernel))
private def w456_3 : List Int := [-1,6,-1,-1,-1,-6,-1,6,6,1,6,1]
private theorem k456_3 : ClosedSkeleton12 w456_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_4 : List Int := [-1,6,1,1,1,-6,-1,6,6,1,6,1]
private theorem k456_4 : ClosedSkeleton12 w456_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_5 : List Int := [-1,-6,-1,-1,-1,6,-1,6,6,1,6,1]
private theorem k456_5 : ClosedSkeleton12 w456_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_6 : List Int := [-1,-1,-1,-6,-1,6,-1,6,6,1,6,1]
private theorem k456_6 : ClosedSkeleton12 w456_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_7 : List Int := [1,1,1,-6,-1,6,-1,6,6,1,6,1]
private theorem k456_7 : ClosedSkeleton12 w456_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_8 : List Int := [-1,-6,1,1,1,6,-1,6,6,1,6,1]
private theorem k456_8 : ClosedSkeleton12 w456_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_9 : List Int := [-6,-1,6,6,6,6,-1,6,6,1,6,1]
private theorem k456_9 : ClosedSkeleton12 w456_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket456 : List (List Int) := [w456_0,w456_1,w456_2,w456_3,w456_4,w456_5,w456_6,w456_7,w456_8,w456_9]
private theorem cov456 : dfaShardWords suffix456 6 = bucket456 := by decide +kernel
theorem close456 (v : List Int) (hv : v ∈ dfaShardWords suffix456 6) : ClosedSkeleton12 v := by
  rw [cov456] at hv
  simp only [bucket456,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k456_0
  · exact hv.symm ▸ k456_1
  · exact hv.symm ▸ k456_2
  · exact hv.symm ▸ k456_3
  · exact hv.symm ▸ k456_4
  · exact hv.symm ▸ k456_5
  · exact hv.symm ▸ k456_6
  · exact hv.symm ▸ k456_7
  · exact hv.symm ▸ k456_8
  · exact hv.symm ▸ k456_9
#print axioms close456
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix457 : List Int := [1,6,6,1,6,1]
private def w457_0 : List Int := [-6,-6,-6,1,1,1,1,6,6,1,6,1]
private theorem k457_0 : ClosedSkeleton12 w457_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_1 : List Int := [6,6,6,1,1,1,1,6,6,1,6,1]
private theorem k457_1 : ClosedSkeleton12 w457_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_2 : List Int := [1,-6,-1,6,1,1,1,6,6,1,6,1]
private theorem k457_2 : ClosedSkeleton12 w457_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_3 : List Int := [1,-6,1,6,1,1,1,6,6,1,6,1]
private theorem k457_3 : ClosedSkeleton12 w457_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_4 : List Int := [-6,1,1,-6,-6,1,1,6,6,1,6,1]
private theorem k457_4 : ClosedSkeleton12 w457_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_4 28 (by decide +kernel))
private def w457_5 : List Int := [1,1,-6,-6,-6,1,1,6,6,1,6,1]
private theorem k457_5 : ClosedSkeleton12 w457_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 28 (by decide +kernel))
private def w457_6 : List Int := [6,6,1,1,6,1,1,6,6,1,6,1]
private theorem k457_6 : ClosedSkeleton12 w457_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_7 : List Int := [1,1,6,6,6,1,1,6,6,1,6,1]
private theorem k457_7 : ClosedSkeleton12 w457_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_8 : List Int := [6,-1,-6,-1,-1,-6,1,6,6,1,6,1]
private theorem k457_8 : ClosedSkeleton12 w457_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 28 (by decide +kernel))
private def w457_9 : List Int := [6,-1,6,-1,-1,-6,1,6,6,1,6,1]
private theorem k457_9 : ClosedSkeleton12 w457_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_10 : List Int := [-6,-6,-1,-6,1,-6,1,6,6,1,6,1]
private theorem k457_10 : ClosedSkeleton12 w457_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_11 : List Int := [-6,-6,-1,6,1,-6,1,6,6,1,6,1]
private theorem k457_11 : ClosedSkeleton12 w457_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_12 : List Int := [-6,-1,-1,-1,-6,-6,1,6,6,1,6,1]
private theorem k457_12 : ClosedSkeleton12 w457_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_13 : List Int := [-6,1,1,1,-6,-6,1,6,6,1,6,1]
private theorem k457_13 : ClosedSkeleton12 w457_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_13 28 (by decide +kernel))
private def w457_14 : List Int := [1,1,-6,1,-6,-6,1,6,6,1,6,1]
private theorem k457_14 : ClosedSkeleton12 w457_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_14 28 (by decide +kernel))
private def w457_15 : List Int := [6,-1,-1,-1,6,6,1,6,6,1,6,1]
private theorem k457_15 : ClosedSkeleton12 w457_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_16 : List Int := [6,1,1,1,6,6,1,6,6,1,6,1]
private theorem k457_16 : ClosedSkeleton12 w457_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 28 (by decide +kernel))
def bucket457 : List (List Int) := [w457_0,w457_1,w457_2,w457_3,w457_4,w457_5,w457_6,w457_7,w457_8,w457_9,w457_10,w457_11,w457_12,w457_13,w457_14,w457_15,w457_16]
private theorem cov457 : dfaShardWords suffix457 6 = bucket457 := by decide +kernel
theorem close457 (v : List Int) (hv : v ∈ dfaShardWords suffix457 6) : ClosedSkeleton12 v := by
  rw [cov457] at hv
  simp only [bucket457,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k457_0
  · exact hv.symm ▸ k457_1
  · exact hv.symm ▸ k457_2
  · exact hv.symm ▸ k457_3
  · exact hv.symm ▸ k457_4
  · exact hv.symm ▸ k457_5
  · exact hv.symm ▸ k457_6
  · exact hv.symm ▸ k457_7
  · exact hv.symm ▸ k457_8
  · exact hv.symm ▸ k457_9
  · exact hv.symm ▸ k457_10
  · exact hv.symm ▸ k457_11
  · exact hv.symm ▸ k457_12
  · exact hv.symm ▸ k457_13
  · exact hv.symm ▸ k457_14
  · exact hv.symm ▸ k457_15
  · exact hv.symm ▸ k457_16
#print axioms close457
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix458 : List Int := [6,6,6,1,6,1]
private def w458_0 : List Int := [1,6,6,-1,-1,-1,6,6,6,1,6,1]
private theorem k458_0 : ClosedSkeleton12 w458_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_1 : List Int := [-1,-1,6,6,-1,-1,6,6,6,1,6,1]
private theorem k458_1 : ClosedSkeleton12 w458_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_2 : List Int := [-6,-1,6,-1,-6,-1,6,6,6,1,6,1]
private theorem k458_2 : ClosedSkeleton12 w458_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w458_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 28 (by decide +kernel))
private def w458_3 : List Int := [1,-6,-6,-6,-6,-1,6,6,6,1,6,1]
private theorem k458_3 : ClosedSkeleton12 w458_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w458_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w458_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_3 28 (by decide +kernel))
private def w458_4 : List Int := [6,1,6,-1,6,-1,6,6,6,1,6,1]
private theorem k458_4 : ClosedSkeleton12 w458_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_5 : List Int := [1,6,6,1,1,1,6,6,6,1,6,1]
private theorem k458_5 : ClosedSkeleton12 w458_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_6 : List Int := [-1,-1,6,6,1,1,6,6,6,1,6,1]
private theorem k458_6 : ClosedSkeleton12 w458_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_7 : List Int := [-6,-1,6,-1,-6,1,6,6,6,1,6,1]
private theorem k458_7 : ClosedSkeleton12 w458_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_8 : List Int := [1,-6,-6,-6,-6,1,6,6,6,1,6,1]
private theorem k458_8 : ClosedSkeleton12 w458_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_9 : List Int := [6,1,6,-1,6,1,6,6,6,1,6,1]
private theorem k458_9 : ClosedSkeleton12 w458_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w458_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w458_9 28 (by decide +kernel))
private def w458_10 : List Int := [6,1,-6,-6,-1,6,6,6,6,1,6,1]
private theorem k458_10 : ClosedSkeleton12 w458_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_11 : List Int := [-1,6,-1,6,1,6,6,6,6,1,6,1]
private theorem k458_11 : ClosedSkeleton12 w458_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_12 : List Int := [1,1,1,1,6,6,6,6,6,1,6,1]
private theorem k458_12 : ClosedSkeleton12 w458_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket458 : List (List Int) := [w458_0,w458_1,w458_2,w458_3,w458_4,w458_5,w458_6,w458_7,w458_8,w458_9,w458_10,w458_11,w458_12]
private theorem cov458 : dfaShardWords suffix458 6 = bucket458 := by decide +kernel
theorem close458 (v : List Int) (hv : v ∈ dfaShardWords suffix458 6) : ClosedSkeleton12 v := by
  rw [cov458] at hv
  simp only [bucket458,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k458_0
  · exact hv.symm ▸ k458_1
  · exact hv.symm ▸ k458_2
  · exact hv.symm ▸ k458_3
  · exact hv.symm ▸ k458_4
  · exact hv.symm ▸ k458_5
  · exact hv.symm ▸ k458_6
  · exact hv.symm ▸ k458_7
  · exact hv.symm ▸ k458_8
  · exact hv.symm ▸ k458_9
  · exact hv.symm ▸ k458_10
  · exact hv.symm ▸ k458_11
  · exact hv.symm ▸ k458_12
#print axioms close458
end AK3.Cost13.Batch
