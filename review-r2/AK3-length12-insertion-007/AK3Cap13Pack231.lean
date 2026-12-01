import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix928 : List Int := [-6,-1,-6,1,6,6]
private def w928_0 : List Int := [1,6,6,-1,-1,-1,-6,-1,-6,1,6,6]
private theorem k928_0 : ClosedSkeleton12 w928_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_1 : List Int := [-1,-1,6,6,-1,-1,-6,-1,-6,1,6,6]
private theorem k928_1 : ClosedSkeleton12 w928_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-1,-6,1,6,6]
private theorem k928_2 : ClosedSkeleton12 w928_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-1,-6,1,6,6]
private theorem k928_3 : ClosedSkeleton12 w928_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_4 : List Int := [6,1,6,-1,6,-1,-6,-1,-6,1,6,6]
private theorem k928_4 : ClosedSkeleton12 w928_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w928_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 28 (by decide +kernel))
private def w928_5 : List Int := [1,6,6,1,1,1,-6,-1,-6,1,6,6]
private theorem k928_5 : ClosedSkeleton12 w928_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_6 : List Int := [-1,-1,6,6,1,1,-6,-1,-6,1,6,6]
private theorem k928_6 : ClosedSkeleton12 w928_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_7 : List Int := [-6,-1,6,-1,-6,1,-6,-1,-6,1,6,6]
private theorem k928_7 : ClosedSkeleton12 w928_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_8 : List Int := [1,-6,-6,-6,-6,1,-6,-1,-6,1,6,6]
private theorem k928_8 : ClosedSkeleton12 w928_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_9 : List Int := [6,1,6,-1,6,1,-6,-1,-6,1,6,6]
private theorem k928_9 : ClosedSkeleton12 w928_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w928_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w928_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w928_9 28 (by decide +kernel))
private def w928_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-1,-6,1,6,6]
private theorem k928_10 : ClosedSkeleton12 w928_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_11 : List Int := [6,6,6,-1,-1,-6,-6,-1,-6,1,6,6]
private theorem k928_11 : ClosedSkeleton12 w928_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-1,-6,1,6,6]
private theorem k928_12 : ClosedSkeleton12 w928_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_13 : List Int := [-1,-6,1,6,1,-6,-6,-1,-6,1,6,6]
private theorem k928_13 : ClosedSkeleton12 w928_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w928_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w928_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_13 28 (by decide +kernel))
private def w928_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-1,-6,1,6,6]
private theorem k928_14 : ClosedSkeleton12 w928_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket928 : List (List Int) := [w928_0,w928_1,w928_2,w928_3,w928_4,w928_5,w928_6,w928_7,w928_8,w928_9,w928_10,w928_11,w928_12,w928_13,w928_14]
private theorem cov928 : dfaShardWords suffix928 6 = bucket928 := by decide +kernel
theorem close928 (v : List Int) (hv : v ∈ dfaShardWords suffix928 6) : ClosedSkeleton12 v := by
  rw [cov928] at hv
  simp only [bucket928,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k928_0
  · exact hv.symm ▸ k928_1
  · exact hv.symm ▸ k928_2
  · exact hv.symm ▸ k928_3
  · exact hv.symm ▸ k928_4
  · exact hv.symm ▸ k928_5
  · exact hv.symm ▸ k928_6
  · exact hv.symm ▸ k928_7
  · exact hv.symm ▸ k928_8
  · exact hv.symm ▸ k928_9
  · exact hv.symm ▸ k928_10
  · exact hv.symm ▸ k928_11
  · exact hv.symm ▸ k928_12
  · exact hv.symm ▸ k928_13
  · exact hv.symm ▸ k928_14
#print axioms close928
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix929 : List Int := [6,-1,-6,1,6,6]
private def w929_0 : List Int := [6,6,-1,-6,-6,-1,6,-1,-6,1,6,6]
private theorem k929_0 : ClosedSkeleton12 w929_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_1 : List Int := [-6,1,1,6,1,1,6,-1,-6,1,6,6]
private theorem k929_1 : ClosedSkeleton12 w929_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_2 : List Int := [6,-1,-6,1,-6,1,6,-1,-6,1,6,6]
private theorem k929_2 : ClosedSkeleton12 w929_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_3 : List Int := [6,-1,6,1,-6,1,6,-1,-6,1,6,6]
private theorem k929_3 : ClosedSkeleton12 w929_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_4 : List Int := [-1,-6,-1,-1,6,1,6,-1,-6,1,6,6]
private theorem k929_4 : ClosedSkeleton12 w929_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_5 : List Int := [-1,-1,-6,-1,-1,6,6,-1,-6,1,6,6]
private theorem k929_5 : ClosedSkeleton12 w929_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w929_6 : List Int := [-1,-1,-6,1,1,6,6,-1,-6,1,6,6]
private theorem k929_6 : ClosedSkeleton12 w929_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket929 : List (List Int) := [w929_0,w929_1,w929_2,w929_3,w929_4,w929_5,w929_6]
private theorem cov929 : dfaShardWords suffix929 6 = bucket929 := by decide +kernel
theorem close929 (v : List Int) (hv : v ∈ dfaShardWords suffix929 6) : ClosedSkeleton12 v := by
  rw [cov929] at hv
  simp only [bucket929,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k929_0
  · exact hv.symm ▸ k929_1
  · exact hv.symm ▸ k929_2
  · exact hv.symm ▸ k929_3
  · exact hv.symm ▸ k929_4
  · exact hv.symm ▸ k929_5
  · exact hv.symm ▸ k929_6
#print axioms close929
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix930 : List Int := [1,1,-6,1,6,6]
private def w930_0 : List Int := [-1,-1,6,1,1,1,1,1,-6,1,6,6]
private theorem k930_0 : ClosedSkeleton12 w930_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_1 : List Int := [6,1,-6,-6,1,1,1,1,-6,1,6,6]
private theorem k930_1 : ClosedSkeleton12 w930_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_2 : List Int := [-1,-6,-6,-1,6,1,1,1,-6,1,6,6]
private theorem k930_2 : ClosedSkeleton12 w930_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_3 : List Int := [1,-6,-1,-1,-1,-6,1,1,-6,1,6,6]
private theorem k930_3 : ClosedSkeleton12 w930_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_4 : List Int := [1,-6,1,1,1,-6,1,1,-6,1,6,6]
private theorem k930_4 : ClosedSkeleton12 w930_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w930_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w930_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_4 28 (by decide +kernel))
private def w930_5 : List Int := [-6,-6,-6,1,-6,-6,1,1,-6,1,6,6]
private theorem k930_5 : ClosedSkeleton12 w930_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_6 : List Int := [6,6,6,1,-6,-6,1,1,-6,1,6,6]
private theorem k930_6 : ClosedSkeleton12 w930_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_7 : List Int := [-1,-6,-6,-6,-1,6,1,1,-6,1,6,6]
private theorem k930_7 : ClosedSkeleton12 w930_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_8 : List Int := [6,6,-1,6,-1,6,1,1,-6,1,6,6]
private theorem k930_8 : ClosedSkeleton12 w930_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_9 : List Int := [-1,6,6,6,-1,6,1,1,-6,1,6,6]
private theorem k930_9 : ClosedSkeleton12 w930_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_10 : List Int := [-6,-1,6,1,1,6,1,1,-6,1,6,6]
private theorem k930_10 : ClosedSkeleton12 w930_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_11 : List Int := [-1,-1,-6,-1,6,6,1,1,-6,1,6,6]
private theorem k930_11 : ClosedSkeleton12 w930_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w930_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 28 (by decide +kernel))
private def w930_12 : List Int := [-1,-1,-6,1,6,6,1,1,-6,1,6,6]
private theorem k930_12 : ClosedSkeleton12 w930_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket930 : List (List Int) := [w930_0,w930_1,w930_2,w930_3,w930_4,w930_5,w930_6,w930_7,w930_8,w930_9,w930_10,w930_11,w930_12]
private theorem cov930 : dfaShardWords suffix930 6 = bucket930 := by decide +kernel
theorem close930 (v : List Int) (hv : v ∈ dfaShardWords suffix930 6) : ClosedSkeleton12 v := by
  rw [cov930] at hv
  simp only [bucket930,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k930_0
  · exact hv.symm ▸ k930_1
  · exact hv.symm ▸ k930_2
  · exact hv.symm ▸ k930_3
  · exact hv.symm ▸ k930_4
  · exact hv.symm ▸ k930_5
  · exact hv.symm ▸ k930_6
  · exact hv.symm ▸ k930_7
  · exact hv.symm ▸ k930_8
  · exact hv.symm ▸ k930_9
  · exact hv.symm ▸ k930_10
  · exact hv.symm ▸ k930_11
  · exact hv.symm ▸ k930_12
#print axioms close930
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix931 : List Int := [-6,1,-6,1,6,6]
private def w931_0 : List Int := [-6,-1,-1,-6,-1,-1,-6,1,-6,1,6,6]
private theorem k931_0 : ClosedSkeleton12 w931_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_1 : List Int := [-6,-1,-6,-1,-6,-1,-6,1,-6,1,6,6]
private theorem k931_1 : ClosedSkeleton12 w931_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w931_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_1 28 (by decide +kernel))
private def w931_2 : List Int := [-1,6,1,1,-6,-1,-6,1,-6,1,6,6]
private theorem k931_2 : ClosedSkeleton12 w931_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w931_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 28 (by decide +kernel))
private def w931_3 : List Int := [1,6,1,1,6,-1,-6,1,-6,1,6,6]
private theorem k931_3 : ClosedSkeleton12 w931_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_4 : List Int := [6,1,6,1,6,-1,-6,1,-6,1,6,6]
private theorem k931_4 : ClosedSkeleton12 w931_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_5 : List Int := [-1,-6,1,1,-6,1,-6,1,-6,1,6,6]
private theorem k931_5 : ClosedSkeleton12 w931_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_6 : List Int := [-6,1,6,-1,6,1,-6,1,-6,1,6,6]
private theorem k931_6 : ClosedSkeleton12 w931_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_7 : List Int := [-6,1,6,1,6,1,-6,1,-6,1,6,6]
private theorem k931_7 : ClosedSkeleton12 w931_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_8 : List Int := [6,6,1,6,6,1,-6,1,-6,1,6,6]
private theorem k931_8 : ClosedSkeleton12 w931_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_9 : List Int := [6,-1,-6,-6,-1,-6,-6,1,-6,1,6,6]
private theorem k931_9 : ClosedSkeleton12 w931_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w931_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_9 28 (by decide +kernel))
private def w931_10 : List Int := [6,-1,6,6,-1,-6,-6,1,-6,1,6,6]
private theorem k931_10 : ClosedSkeleton12 w931_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_11 : List Int := [6,1,1,1,1,-6,-6,1,-6,1,6,6]
private theorem k931_11 : ClosedSkeleton12 w931_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_12 : List Int := [-1,-6,1,-6,1,-6,-6,1,-6,1,6,6]
private theorem k931_12 : ClosedSkeleton12 w931_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_13 : List Int := [1,-6,-6,1,-6,-6,-6,1,-6,1,6,6]
private theorem k931_13 : ClosedSkeleton12 w931_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket931 : List (List Int) := [w931_0,w931_1,w931_2,w931_3,w931_4,w931_5,w931_6,w931_7,w931_8,w931_9,w931_10,w931_11,w931_12,w931_13]
private theorem cov931 : dfaShardWords suffix931 6 = bucket931 := by decide +kernel
theorem close931 (v : List Int) (hv : v ∈ dfaShardWords suffix931 6) : ClosedSkeleton12 v := by
  rw [cov931] at hv
  simp only [bucket931,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k931_0
  · exact hv.symm ▸ k931_1
  · exact hv.symm ▸ k931_2
  · exact hv.symm ▸ k931_3
  · exact hv.symm ▸ k931_4
  · exact hv.symm ▸ k931_5
  · exact hv.symm ▸ k931_6
  · exact hv.symm ▸ k931_7
  · exact hv.symm ▸ k931_8
  · exact hv.symm ▸ k931_9
  · exact hv.symm ▸ k931_10
  · exact hv.symm ▸ k931_11
  · exact hv.symm ▸ k931_12
  · exact hv.symm ▸ k931_13
#print axioms close931
end AK3.Cost13.Batch
