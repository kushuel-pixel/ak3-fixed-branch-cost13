import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix756 : List Int := [-1,-1,-1,-6,-1,6]
private def w756_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-1,-1,-6,-1,6]
private theorem k756_0 : ClosedSkeleton12 w756_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_1 : List Int := [6,6,6,-1,-1,-1,-1,-1,-1,-6,-1,6]
private theorem k756_1 : ClosedSkeleton12 w756_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-1,-1,-6,-1,6]
private theorem k756_2 : ClosedSkeleton12 w756_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_3 : ClosedSkeleton12 w756_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_3 28 (by decide +kernel))
private def w756_4 : List Int := [1,6,6,-1,6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_4 : ClosedSkeleton12 w756_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w756_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_4 28 (by decide +kernel))
private def w756_5 : List Int := [1,6,6,1,6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_5 : ClosedSkeleton12 w756_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_6 : List Int := [-1,-1,6,6,6,-1,-1,-1,-1,-6,-1,6]
private theorem k756_6 : ClosedSkeleton12 w756_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_7 : ClosedSkeleton12 w756_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w756_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_7 28 (by decide +kernel))
private def w756_8 : List Int := [6,-1,6,-1,-1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_8 : ClosedSkeleton12 w756_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w756_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_8 28 (by decide +kernel))
private def w756_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_9 : ClosedSkeleton12 w756_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_10 : List Int := [-6,-6,-1,6,1,-6,-1,-1,-1,-6,-1,6]
private theorem k756_10 : ClosedSkeleton12 w756_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-1,-1,-6,-1,6]
private theorem k756_11 : ClosedSkeleton12 w756_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_12 : List Int := [-6,1,1,1,-6,-6,-1,-1,-1,-6,-1,6]
private theorem k756_12 : ClosedSkeleton12 w756_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_12 28 (by decide +kernel))
private def w756_13 : List Int := [1,1,-6,1,-6,-6,-1,-1,-1,-6,-1,6]
private theorem k756_13 : ClosedSkeleton12 w756_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w756_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w756_13 28 (by decide +kernel))
private def w756_14 : List Int := [6,-1,-1,-1,6,6,-1,-1,-1,-6,-1,6]
private theorem k756_14 : ClosedSkeleton12 w756_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w756_15 : List Int := [6,1,1,1,6,6,-1,-1,-1,-6,-1,6]
private theorem k756_15 : ClosedSkeleton12 w756_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket756 : List (List Int) := [w756_0,w756_1,w756_2,w756_3,w756_4,w756_5,w756_6,w756_7,w756_8,w756_9,w756_10,w756_11,w756_12,w756_13,w756_14,w756_15]
private theorem cov756 : dfaShardWords suffix756 6 = bucket756 := by decide +kernel
theorem close756 (v : List Int) (hv : v ∈ dfaShardWords suffix756 6) : ClosedSkeleton12 v := by
  rw [cov756] at hv
  simp only [bucket756,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k756_0
  · exact hv.symm ▸ k756_1
  · exact hv.symm ▸ k756_2
  · exact hv.symm ▸ k756_3
  · exact hv.symm ▸ k756_4
  · exact hv.symm ▸ k756_5
  · exact hv.symm ▸ k756_6
  · exact hv.symm ▸ k756_7
  · exact hv.symm ▸ k756_8
  · exact hv.symm ▸ k756_9
  · exact hv.symm ▸ k756_10
  · exact hv.symm ▸ k756_11
  · exact hv.symm ▸ k756_12
  · exact hv.symm ▸ k756_13
  · exact hv.symm ▸ k756_14
  · exact hv.symm ▸ k756_15
#print axioms close756
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix757 : List Int := [-6,-1,-1,-6,-1,6]
private def w757_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-1,-1,-6,-1,6]
private theorem k757_0 : ClosedSkeleton12 w757_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_1 : ClosedSkeleton12 w757_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_1 28 (by decide +kernel))
private def w757_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_2 : ClosedSkeleton12 w757_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 28 (by decide +kernel))
private def w757_3 : List Int := [-1,6,-1,-1,6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_3 : ClosedSkeleton12 w757_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 28 (by decide +kernel))
private def w757_4 : List Int := [-6,-1,-6,1,6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_4 : ClosedSkeleton12 w757_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_4 28 (by decide +kernel))
private def w757_5 : List Int := [-1,-6,-6,1,1,1,-6,-1,-1,-6,-1,6]
private theorem k757_5 : ClosedSkeleton12 w757_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_6 : List Int := [1,6,1,1,-6,1,-6,-1,-1,-6,-1,6]
private theorem k757_6 : ClosedSkeleton12 w757_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_7 : List Int := [6,1,6,1,-6,1,-6,-1,-1,-6,-1,6]
private theorem k757_7 : ClosedSkeleton12 w757_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_8 : List Int := [-6,1,-6,-1,6,1,-6,-1,-1,-6,-1,6]
private theorem k757_8 : ClosedSkeleton12 w757_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 28 (by decide +kernel))
private def w757_9 : List Int := [6,1,-6,1,6,1,-6,-1,-1,-6,-1,6]
private theorem k757_9 : ClosedSkeleton12 w757_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 28 (by decide +kernel))
private def w757_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-1,-1,-6,-1,6]
private theorem k757_10 : ClosedSkeleton12 w757_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 28 (by decide +kernel))
private def w757_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-1,-1,-6,-1,6]
private theorem k757_11 : ClosedSkeleton12 w757_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket757 : List (List Int) := [w757_0,w757_1,w757_2,w757_3,w757_4,w757_5,w757_6,w757_7,w757_8,w757_9,w757_10,w757_11]
private theorem cov757 : dfaShardWords suffix757 6 = bucket757 := by decide +kernel
theorem close757 (v : List Int) (hv : v ∈ dfaShardWords suffix757 6) : ClosedSkeleton12 v := by
  rw [cov757] at hv
  simp only [bucket757,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k757_0
  · exact hv.symm ▸ k757_1
  · exact hv.symm ▸ k757_2
  · exact hv.symm ▸ k757_3
  · exact hv.symm ▸ k757_4
  · exact hv.symm ▸ k757_5
  · exact hv.symm ▸ k757_6
  · exact hv.symm ▸ k757_7
  · exact hv.symm ▸ k757_8
  · exact hv.symm ▸ k757_9
  · exact hv.symm ▸ k757_10
  · exact hv.symm ▸ k757_11
#print axioms close757
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix758 : List Int := [6,-1,-1,-6,-1,6]
private def w758_0 : List Int := [6,6,-1,-1,-1,-1,6,-1,-1,-6,-1,6]
private theorem k758_0 : ClosedSkeleton12 w758_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_1 : List Int := [-1,6,6,-1,-1,-1,6,-1,-1,-6,-1,6]
private theorem k758_1 : ClosedSkeleton12 w758_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_2 : List Int := [-6,-1,6,1,-6,-1,6,-1,-1,-6,-1,6]
private theorem k758_2 : ClosedSkeleton12 w758_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_3 : List Int := [6,-1,-6,1,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_3 : ClosedSkeleton12 w758_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_4 : List Int := [6,-1,6,1,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_4 : ClosedSkeleton12 w758_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_5 : List Int := [-1,-1,-1,6,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_5 : ClosedSkeleton12 w758_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w758_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_5 28 (by decide +kernel))
private def w758_6 : List Int := [1,1,1,6,6,-1,6,-1,-1,-6,-1,6]
private theorem k758_6 : ClosedSkeleton12 w758_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_7 : List Int := [-1,6,6,1,1,1,6,-1,-1,-6,-1,6]
private theorem k758_7 : ClosedSkeleton12 w758_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_8 : List Int := [-6,-6,-6,-6,1,1,6,-1,-1,-6,-1,6]
private theorem k758_8 : ClosedSkeleton12 w758_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w758_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_8 28 (by decide +kernel))
private def w758_9 : List Int := [-6,1,6,-1,-6,1,6,-1,-1,-6,-1,6]
private theorem k758_9 : ClosedSkeleton12 w758_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_10 : List Int := [-6,1,6,1,-6,1,6,-1,-1,-6,-1,6]
private theorem k758_10 : ClosedSkeleton12 w758_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w758_10 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_10 28 (by decide +kernel))
private def w758_11 : List Int := [6,1,-6,-1,6,1,6,-1,-1,-6,-1,6]
private theorem k758_11 : ClosedSkeleton12 w758_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_11 28 (by decide +kernel))
private def w758_12 : List Int := [-1,6,1,-6,-1,6,6,-1,-1,-6,-1,6]
private theorem k758_12 : ClosedSkeleton12 w758_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_13 : List Int := [-1,6,1,6,-1,6,6,-1,-1,-6,-1,6]
private theorem k758_13 : ClosedSkeleton12 w758_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w758_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w758_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w758_13 28 (by decide +kernel))
private def w758_14 : List Int := [1,6,-1,-6,1,6,6,-1,-1,-6,-1,6]
private theorem k758_14 : ClosedSkeleton12 w758_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_15 : List Int := [-1,-1,-1,-1,6,6,6,-1,-1,-6,-1,6]
private theorem k758_15 : ClosedSkeleton12 w758_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w758_16 : List Int := [-6,1,1,6,6,6,6,-1,-1,-6,-1,6]
private theorem k758_16 : ClosedSkeleton12 w758_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket758 : List (List Int) := [w758_0,w758_1,w758_2,w758_3,w758_4,w758_5,w758_6,w758_7,w758_8,w758_9,w758_10,w758_11,w758_12,w758_13,w758_14,w758_15,w758_16]
private theorem cov758 : dfaShardWords suffix758 6 = bucket758 := by decide +kernel
theorem close758 (v : List Int) (hv : v ∈ dfaShardWords suffix758 6) : ClosedSkeleton12 v := by
  rw [cov758] at hv
  simp only [bucket758,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k758_0
  · exact hv.symm ▸ k758_1
  · exact hv.symm ▸ k758_2
  · exact hv.symm ▸ k758_3
  · exact hv.symm ▸ k758_4
  · exact hv.symm ▸ k758_5
  · exact hv.symm ▸ k758_6
  · exact hv.symm ▸ k758_7
  · exact hv.symm ▸ k758_8
  · exact hv.symm ▸ k758_9
  · exact hv.symm ▸ k758_10
  · exact hv.symm ▸ k758_11
  · exact hv.symm ▸ k758_12
  · exact hv.symm ▸ k758_13
  · exact hv.symm ▸ k758_14
  · exact hv.symm ▸ k758_15
  · exact hv.symm ▸ k758_16
#print axioms close758
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix759 : List Int := [-1,-6,-1,-6,-1,6]
private def w759_0 : List Int := [6,1,6,-1,-1,-1,-1,-6,-1,-6,-1,6]
private theorem k759_0 : ClosedSkeleton12 w759_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_1 : List Int := [-1,6,-1,-6,-6,-1,-1,-6,-1,-6,-1,6]
private theorem k759_1 : ClosedSkeleton12 w759_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_2 : List Int := [1,1,6,-1,6,-1,-1,-6,-1,-6,-1,6]
private theorem k759_2 : ClosedSkeleton12 w759_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w759_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w759_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_2 28 (by decide +kernel))
private def w759_3 : List Int := [-6,-1,-1,-6,1,-6,-1,-6,-1,-6,-1,6]
private theorem k759_3 : ClosedSkeleton12 w759_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_4 : List Int := [6,-1,-6,-1,-6,-6,-1,-6,-1,-6,-1,6]
private theorem k759_4 : ClosedSkeleton12 w759_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_5 : List Int := [6,-1,6,-1,-6,-6,-1,-6,-1,-6,-1,6]
private theorem k759_5 : ClosedSkeleton12 w759_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_6 : List Int := [6,1,1,-6,-1,6,-1,-6,-1,-6,-1,6]
private theorem k759_6 : ClosedSkeleton12 w759_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_7 : List Int := [6,1,1,6,-1,6,-1,-6,-1,-6,-1,6]
private theorem k759_7 : ClosedSkeleton12 w759_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_8 : List Int := [6,6,6,6,1,6,-1,-6,-1,-6,-1,6]
private theorem k759_8 : ClosedSkeleton12 w759_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w759_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 28 (by decide +kernel))
private def w759_9 : List Int := [-6,1,-6,1,6,6,-1,-6,-1,-6,-1,6]
private theorem k759_9 : ClosedSkeleton12 w759_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket759 : List (List Int) := [w759_0,w759_1,w759_2,w759_3,w759_4,w759_5,w759_6,w759_7,w759_8,w759_9]
private theorem cov759 : dfaShardWords suffix759 6 = bucket759 := by decide +kernel
theorem close759 (v : List Int) (hv : v ∈ dfaShardWords suffix759 6) : ClosedSkeleton12 v := by
  rw [cov759] at hv
  simp only [bucket759,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k759_0
  · exact hv.symm ▸ k759_1
  · exact hv.symm ▸ k759_2
  · exact hv.symm ▸ k759_3
  · exact hv.symm ▸ k759_4
  · exact hv.symm ▸ k759_5
  · exact hv.symm ▸ k759_6
  · exact hv.symm ▸ k759_7
  · exact hv.symm ▸ k759_8
  · exact hv.symm ▸ k759_9
#print axioms close759
end AK3.Cost13.Batch
