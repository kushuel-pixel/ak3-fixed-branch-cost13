import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix555 : List Int := [-1,6,1,6,-1,-6]
private def w555_0 : List Int := [-1,-6,-6,-6,-1,-1,-1,6,1,6,-1,-6]
private theorem k555_0 : ClosedSkeleton12 w555_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_1 : List Int := [6,6,-1,6,-1,-1,-1,6,1,6,-1,-6]
private theorem k555_1 : ClosedSkeleton12 w555_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_2 : List Int := [-1,6,6,6,-1,-1,-1,6,1,6,-1,-6]
private theorem k555_2 : ClosedSkeleton12 w555_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_3 : List Int := [1,-6,-1,-6,-6,-1,-1,6,1,6,-1,-6]
private theorem k555_3 : ClosedSkeleton12 w555_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_4 : List Int := [1,-6,1,-6,-6,-1,-1,6,1,6,-1,-6]
private theorem k555_4 : ClosedSkeleton12 w555_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_5 : List Int := [-1,-1,-6,-1,6,-1,-1,6,1,6,-1,-6]
private theorem k555_5 : ClosedSkeleton12 w555_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_6 : List Int := [-1,-1,-6,1,6,-1,-1,6,1,6,-1,-6]
private theorem k555_6 : ClosedSkeleton12 w555_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_7 : List Int := [-6,-6,-1,-1,-1,-6,-1,6,1,6,-1,-6]
private theorem k555_7 : ClosedSkeleton12 w555_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_8 : List Int := [-6,-6,1,1,1,-6,-1,6,1,6,-1,-6]
private theorem k555_8 : ClosedSkeleton12 w555_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_9 : List Int := [6,1,1,-6,1,-6,-1,6,1,6,-1,-6]
private theorem k555_9 : ClosedSkeleton12 w555_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_10 : List Int := [6,1,1,6,1,-6,-1,6,1,6,-1,-6]
private theorem k555_10 : ClosedSkeleton12 w555_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_10 28 (by decide +kernel))
private def w555_11 : List Int := [-1,-6,-1,-1,-6,-6,-1,6,1,6,-1,-6]
private theorem k555_11 : ClosedSkeleton12 w555_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_12 : List Int := [-1,-1,-1,-6,-6,-6,-1,6,1,6,-1,-6]
private theorem k555_12 : ClosedSkeleton12 w555_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_13 : List Int := [1,1,1,-6,-6,-6,-1,6,1,6,-1,-6]
private theorem k555_13 : ClosedSkeleton12 w555_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_14 : List Int := [6,6,-1,-1,-1,6,-1,6,1,6,-1,-6]
private theorem k555_14 : ClosedSkeleton12 w555_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_15 : List Int := [-1,6,6,-1,-1,6,-1,6,1,6,-1,-6]
private theorem k555_15 : ClosedSkeleton12 w555_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_16 : List Int := [6,6,1,1,1,6,-1,6,1,6,-1,-6]
private theorem k555_16 : ClosedSkeleton12 w555_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_17 : List Int := [1,1,6,6,1,6,-1,6,1,6,-1,-6]
private theorem k555_17 : ClosedSkeleton12 w555_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_18 : List Int := [6,-1,-6,1,6,6,-1,6,1,6,-1,-6]
private theorem k555_18 : ClosedSkeleton12 w555_18 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w555_18 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_18 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_18 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_18 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_18 28 (by decide +kernel))
private def w555_19 : List Int := [6,-1,6,1,6,6,-1,6,1,6,-1,-6]
private theorem k555_19 : ClosedSkeleton12 w555_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_20 : List Int := [-1,-1,-1,6,6,6,-1,6,1,6,-1,-6]
private theorem k555_20 : ClosedSkeleton12 w555_20 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_21 : List Int := [1,1,1,6,6,6,-1,6,1,6,-1,-6]
private theorem k555_21 : ClosedSkeleton12 w555_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket555 : List (List Int) := [w555_0,w555_1,w555_2,w555_3,w555_4,w555_5,w555_6,w555_7,w555_8,w555_9,w555_10,w555_11,w555_12,w555_13,w555_14,w555_15,w555_16,w555_17,w555_18,w555_19,w555_20,w555_21]
private theorem cov555 : dfaShardWords suffix555 6 = bucket555 := by decide +kernel
theorem close555 (v : List Int) (hv : v ∈ dfaShardWords suffix555 6) : ClosedSkeleton12 v := by
  rw [cov555] at hv
  simp only [bucket555,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k555_0
  · exact hv.symm ▸ k555_1
  · exact hv.symm ▸ k555_2
  · exact hv.symm ▸ k555_3
  · exact hv.symm ▸ k555_4
  · exact hv.symm ▸ k555_5
  · exact hv.symm ▸ k555_6
  · exact hv.symm ▸ k555_7
  · exact hv.symm ▸ k555_8
  · exact hv.symm ▸ k555_9
  · exact hv.symm ▸ k555_10
  · exact hv.symm ▸ k555_11
  · exact hv.symm ▸ k555_12
  · exact hv.symm ▸ k555_13
  · exact hv.symm ▸ k555_14
  · exact hv.symm ▸ k555_15
  · exact hv.symm ▸ k555_16
  · exact hv.symm ▸ k555_17
  · exact hv.symm ▸ k555_18
  · exact hv.symm ▸ k555_19
  · exact hv.symm ▸ k555_20
  · exact hv.symm ▸ k555_21
#print axioms close555
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix556 : List Int := [1,6,1,6,-1,-6]
private def w556_0 : List Int := [-1,-6,-6,-6,1,1,1,6,1,6,-1,-6]
private theorem k556_0 : ClosedSkeleton12 w556_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_1 : List Int := [6,6,-1,6,1,1,1,6,1,6,-1,-6]
private theorem k556_1 : ClosedSkeleton12 w556_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_2 : List Int := [-1,6,6,6,1,1,1,6,1,6,-1,-6]
private theorem k556_2 : ClosedSkeleton12 w556_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_3 : List Int := [6,-1,-1,-1,-6,1,1,6,1,6,-1,-6]
private theorem k556_3 : ClosedSkeleton12 w556_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 28 (by decide +kernel))
private def w556_4 : List Int := [6,1,1,1,-6,1,1,6,1,6,-1,-6]
private theorem k556_4 : ClosedSkeleton12 w556_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_4 28 (by decide +kernel))
private def w556_5 : List Int := [-1,-6,1,-6,-6,1,1,6,1,6,-1,-6]
private theorem k556_5 : ClosedSkeleton12 w556_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_5 28 (by decide +kernel))
private def w556_6 : List Int := [-6,-1,-1,-1,6,1,1,6,1,6,-1,-6]
private theorem k556_6 : ClosedSkeleton12 w556_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_6 28 (by decide +kernel))
private def w556_7 : List Int := [-6,1,1,1,6,1,1,6,1,6,-1,-6]
private theorem k556_7 : ClosedSkeleton12 w556_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_8 : List Int := [1,1,-6,1,6,1,1,6,1,6,-1,-6]
private theorem k556_8 : ClosedSkeleton12 w556_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_9 : List Int := [6,-1,-1,6,-1,-6,1,6,1,6,-1,-6]
private theorem k556_9 : ClosedSkeleton12 w556_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_10 : List Int := [1,-6,-1,-1,-6,-6,1,6,1,6,-1,-6]
private theorem k556_10 : ClosedSkeleton12 w556_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_11 : List Int := [1,-6,1,1,-6,-6,1,6,1,6,-1,-6]
private theorem k556_11 : ClosedSkeleton12 w556_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_12 : List Int := [1,6,6,-1,-1,6,1,6,1,6,-1,-6]
private theorem k556_12 : ClosedSkeleton12 w556_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_13 : List Int := [-1,-1,6,6,-1,6,1,6,1,6,-1,-6]
private theorem k556_13 : ClosedSkeleton12 w556_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_14 : List Int := [1,6,6,1,1,6,1,6,1,6,-1,-6]
private theorem k556_14 : ClosedSkeleton12 w556_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 28 (by decide +kernel))
private def w556_15 : List Int := [-1,-1,6,6,1,6,1,6,1,6,-1,-6]
private theorem k556_15 : ClosedSkeleton12 w556_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_15 28 (by decide +kernel))
private def w556_16 : List Int := [6,1,6,-1,6,6,1,6,1,6,-1,-6]
private theorem k556_16 : ClosedSkeleton12 w556_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 28 (by decide +kernel))
def bucket556 : List (List Int) := [w556_0,w556_1,w556_2,w556_3,w556_4,w556_5,w556_6,w556_7,w556_8,w556_9,w556_10,w556_11,w556_12,w556_13,w556_14,w556_15,w556_16]
private theorem cov556 : dfaShardWords suffix556 6 = bucket556 := by decide +kernel
theorem close556 (v : List Int) (hv : v ∈ dfaShardWords suffix556 6) : ClosedSkeleton12 v := by
  rw [cov556] at hv
  simp only [bucket556,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k556_0
  · exact hv.symm ▸ k556_1
  · exact hv.symm ▸ k556_2
  · exact hv.symm ▸ k556_3
  · exact hv.symm ▸ k556_4
  · exact hv.symm ▸ k556_5
  · exact hv.symm ▸ k556_6
  · exact hv.symm ▸ k556_7
  · exact hv.symm ▸ k556_8
  · exact hv.symm ▸ k556_9
  · exact hv.symm ▸ k556_10
  · exact hv.symm ▸ k556_11
  · exact hv.symm ▸ k556_12
  · exact hv.symm ▸ k556_13
  · exact hv.symm ▸ k556_14
  · exact hv.symm ▸ k556_15
  · exact hv.symm ▸ k556_16
#print axioms close556
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix557 : List Int := [6,6,1,6,-1,-6]
private def w557_0 : List Int := [1,1,-6,-1,-1,-1,6,6,1,6,-1,-6]
private theorem k557_0 : ClosedSkeleton12 w557_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_1 : List Int := [6,6,6,6,6,-1,6,6,1,6,-1,-6]
private theorem k557_1 : ClosedSkeleton12 w557_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_2 : List Int := [-6,1,1,1,1,1,6,6,1,6,-1,-6]
private theorem k557_2 : ClosedSkeleton12 w557_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w557_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_2 28 (by decide +kernel))
private def w557_3 : List Int := [1,1,-6,1,1,1,6,6,1,6,-1,-6]
private theorem k557_3 : ClosedSkeleton12 w557_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_4 : List Int := [-1,6,-1,-1,-1,6,6,6,1,6,-1,-6]
private theorem k557_4 : ClosedSkeleton12 w557_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_5 : List Int := [-1,6,1,1,1,6,6,6,1,6,-1,-6]
private theorem k557_5 : ClosedSkeleton12 w557_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w557_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_5 28 (by decide +kernel))
private def w557_6 : List Int := [-6,-6,-6,-1,6,6,6,6,1,6,-1,-6]
private theorem k557_6 : ClosedSkeleton12 w557_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_7 : List Int := [6,6,6,-1,6,6,6,6,1,6,-1,-6]
private theorem k557_7 : ClosedSkeleton12 w557_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket557 : List (List Int) := [w557_0,w557_1,w557_2,w557_3,w557_4,w557_5,w557_6,w557_7]
private theorem cov557 : dfaShardWords suffix557 6 = bucket557 := by decide +kernel
theorem close557 (v : List Int) (hv : v ∈ dfaShardWords suffix557 6) : ClosedSkeleton12 v := by
  rw [cov557] at hv
  simp only [bucket557,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k557_0
  · exact hv.symm ▸ k557_1
  · exact hv.symm ▸ k557_2
  · exact hv.symm ▸ k557_3
  · exact hv.symm ▸ k557_4
  · exact hv.symm ▸ k557_5
  · exact hv.symm ▸ k557_6
  · exact hv.symm ▸ k557_7
#print axioms close557
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix558 : List Int := [-1,-1,6,6,-1,-6]
private def w558_0 : List Int := [-1,-6,-6,-1,-1,-1,-1,-1,6,6,-1,-6]
private theorem k558_0 : ClosedSkeleton12 w558_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w558_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_0 28 (by decide +kernel))
private def w558_1 : List Int := [-1,6,-1,-1,-6,-1,-1,-1,6,6,-1,-6]
private theorem k558_1 : ClosedSkeleton12 w558_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_2 : List Int := [-6,-1,-6,1,-6,-1,-1,-1,6,6,-1,-6]
private theorem k558_2 : ClosedSkeleton12 w558_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 28 (by decide +kernel))
private def w558_3 : List Int := [-1,6,-1,-1,6,-1,-1,-1,6,6,-1,-6]
private theorem k558_3 : ClosedSkeleton12 w558_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_4 : List Int := [-6,-1,-6,1,6,-1,-1,-1,6,6,-1,-6]
private theorem k558_4 : ClosedSkeleton12 w558_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_5 : List Int := [-6,-1,-1,-1,-1,-6,-1,-1,6,6,-1,-6]
private theorem k558_5 : ClosedSkeleton12 w558_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w558_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_5 28 (by decide +kernel))
private def w558_6 : List Int := [-1,-1,-1,-1,-6,-6,-1,-1,6,6,-1,-6]
private theorem k558_6 : ClosedSkeleton12 w558_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_7 : List Int := [-1,-6,1,6,-1,6,-1,-1,6,6,-1,-6]
private theorem k558_7 : ClosedSkeleton12 w558_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_8 : List Int := [-6,-6,-6,1,1,6,-1,-1,6,6,-1,-6]
private theorem k558_8 : ClosedSkeleton12 w558_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_9 : List Int := [6,6,6,1,1,6,-1,-1,6,6,-1,-6]
private theorem k558_9 : ClosedSkeleton12 w558_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_10 : List Int := [1,-6,-1,6,1,6,-1,-1,6,6,-1,-6]
private theorem k558_10 : ClosedSkeleton12 w558_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_11 : List Int := [1,-6,1,6,1,6,-1,-1,6,6,-1,-6]
private theorem k558_11 : ClosedSkeleton12 w558_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_12 : List Int := [6,6,1,1,6,6,-1,-1,6,6,-1,-6]
private theorem k558_12 : ClosedSkeleton12 w558_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_13 : List Int := [1,1,6,6,6,6,-1,-1,6,6,-1,-6]
private theorem k558_13 : ClosedSkeleton12 w558_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket558 : List (List Int) := [w558_0,w558_1,w558_2,w558_3,w558_4,w558_5,w558_6,w558_7,w558_8,w558_9,w558_10,w558_11,w558_12,w558_13]
private theorem cov558 : dfaShardWords suffix558 6 = bucket558 := by decide +kernel
theorem close558 (v : List Int) (hv : v ∈ dfaShardWords suffix558 6) : ClosedSkeleton12 v := by
  rw [cov558] at hv
  simp only [bucket558,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k558_0
  · exact hv.symm ▸ k558_1
  · exact hv.symm ▸ k558_2
  · exact hv.symm ▸ k558_3
  · exact hv.symm ▸ k558_4
  · exact hv.symm ▸ k558_5
  · exact hv.symm ▸ k558_6
  · exact hv.symm ▸ k558_7
  · exact hv.symm ▸ k558_8
  · exact hv.symm ▸ k558_9
  · exact hv.symm ▸ k558_10
  · exact hv.symm ▸ k558_11
  · exact hv.symm ▸ k558_12
  · exact hv.symm ▸ k558_13
#print axioms close558
end AK3.Cost13.Batch
