import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix599 : List Int := [-6,-6,-1,-6,1,-6]
private def w599_0 : List Int := [-1,-6,1,6,-1,-1,-6,-6,-1,-6,1,-6]
private theorem k599_0 : ClosedSkeleton12 w599_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_1 : List Int := [-6,1,1,-6,-6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_1 : ClosedSkeleton12 w599_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_2 : List Int := [1,1,-6,-6,-6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_2 : ClosedSkeleton12 w599_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_3 : List Int := [6,6,1,1,6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_3 : ClosedSkeleton12 w599_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_4 : List Int := [1,1,6,6,6,-1,-6,-6,-1,-6,1,-6]
private theorem k599_4 : ClosedSkeleton12 w599_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w599_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_4 28 (by decide +kernel))
private def w599_5 : List Int := [-6,-1,-6,-6,1,1,-6,-6,-1,-6,1,-6]
private theorem k599_5 : ClosedSkeleton12 w599_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w599_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w599_5 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w599_5 28 (by decide +kernel))
private def w599_6 : List Int := [-1,6,6,1,6,1,-6,-6,-1,-6,1,-6]
private theorem k599_6 : ClosedSkeleton12 w599_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_7 : List Int := [1,6,-1,-1,-1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_7 : ClosedSkeleton12 w599_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_7 28 (by decide +kernel))
private def w599_8 : List Int := [-6,-6,1,6,-1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_8 : ClosedSkeleton12 w599_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_9 : List Int := [1,6,1,1,1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_9 : ClosedSkeleton12 w599_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_10 : List Int := [6,1,6,1,1,-6,-6,-6,-1,-6,1,-6]
private theorem k599_10 : ClosedSkeleton12 w599_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w599_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w599_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w599_10 28 (by decide +kernel))
private def w599_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,-6,-1,-6,1,-6]
private theorem k599_11 : ClosedSkeleton12 w599_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w599_12 : List Int := [-1,-1,-6,1,-6,-6,-6,-6,-1,-6,1,-6]
private theorem k599_12 : ClosedSkeleton12 w599_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket599 : List (List Int) := [w599_0,w599_1,w599_2,w599_3,w599_4,w599_5,w599_6,w599_7,w599_8,w599_9,w599_10,w599_11,w599_12]
private theorem cov599 : dfaShardWords suffix599 6 = bucket599 := by decide +kernel
theorem close599 (v : List Int) (hv : v ∈ dfaShardWords suffix599 6) : ClosedSkeleton12 v := by
  rw [cov599] at hv
  simp only [bucket599,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k599_0
  · exact hv.symm ▸ k599_1
  · exact hv.symm ▸ k599_2
  · exact hv.symm ▸ k599_3
  · exact hv.symm ▸ k599_4
  · exact hv.symm ▸ k599_5
  · exact hv.symm ▸ k599_6
  · exact hv.symm ▸ k599_7
  · exact hv.symm ▸ k599_8
  · exact hv.symm ▸ k599_9
  · exact hv.symm ▸ k599_10
  · exact hv.symm ▸ k599_11
  · exact hv.symm ▸ k599_12
#print axioms close599
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix600 : List Int := [-1,6,-1,-6,1,-6]
private def w600_0 : List Int := [-6,-1,6,-1,-1,-1,-1,6,-1,-6,1,-6]
private theorem k600_0 : ClosedSkeleton12 w600_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w600_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w600_0 28 (by decide +kernel))
private def w600_1 : List Int := [1,-6,-6,-6,-1,-1,-1,6,-1,-6,1,-6]
private theorem k600_1 : ClosedSkeleton12 w600_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_2 : List Int := [1,6,6,6,-1,-1,-1,6,-1,-6,1,-6]
private theorem k600_2 : ClosedSkeleton12 w600_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_3 : List Int := [6,-1,-1,-1,-6,-1,-1,6,-1,-6,1,-6]
private theorem k600_3 : ClosedSkeleton12 w600_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_4 : List Int := [6,1,1,1,-6,-1,-1,6,-1,-6,1,-6]
private theorem k600_4 : ClosedSkeleton12 w600_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_5 : List Int := [-1,-6,1,-6,-6,-1,-1,6,-1,-6,1,-6]
private theorem k600_5 : ClosedSkeleton12 w600_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w600_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 28 (by decide +kernel))
private def w600_6 : List Int := [-6,-1,-1,-1,6,-1,-1,6,-1,-6,1,-6]
private theorem k600_6 : ClosedSkeleton12 w600_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_7 : List Int := [-6,1,1,1,6,-1,-1,6,-1,-6,1,-6]
private theorem k600_7 : ClosedSkeleton12 w600_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_8 : List Int := [1,1,-6,1,6,-1,-1,6,-1,-6,1,-6]
private theorem k600_8 : ClosedSkeleton12 w600_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_9 : List Int := [-6,-6,-6,-6,-1,6,-1,6,-1,-6,1,-6]
private theorem k600_9 : ClosedSkeleton12 w600_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w600_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 28 (by decide +kernel))
def bucket600 : List (List Int) := [w600_0,w600_1,w600_2,w600_3,w600_4,w600_5,w600_6,w600_7,w600_8,w600_9]
private theorem cov600 : dfaShardWords suffix600 6 = bucket600 := by decide +kernel
theorem close600 (v : List Int) (hv : v ∈ dfaShardWords suffix600 6) : ClosedSkeleton12 v := by
  rw [cov600] at hv
  simp only [bucket600,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k600_0
  · exact hv.symm ▸ k600_1
  · exact hv.symm ▸ k600_2
  · exact hv.symm ▸ k600_3
  · exact hv.symm ▸ k600_4
  · exact hv.symm ▸ k600_5
  · exact hv.symm ▸ k600_6
  · exact hv.symm ▸ k600_7
  · exact hv.symm ▸ k600_8
  · exact hv.symm ▸ k600_9
#print axioms close600
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix601 : List Int := [1,6,-1,-6,1,-6]
private def w601_0 : List Int := [1,-6,-6,-6,1,1,1,6,-1,-6,1,-6]
private theorem k601_0 : ClosedSkeleton12 w601_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_1 : List Int := [1,6,6,6,1,1,1,6,-1,-6,1,-6]
private theorem k601_1 : ClosedSkeleton12 w601_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w601_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w601_1 28 (by decide +kernel))
private def w601_2 : List Int := [-6,-6,-1,-1,-1,-6,1,6,-1,-6,1,-6]
private theorem k601_2 : ClosedSkeleton12 w601_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_3 : List Int := [-6,-6,1,1,1,-6,1,6,-1,-6,1,-6]
private theorem k601_3 : ClosedSkeleton12 w601_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_4 : List Int := [6,1,1,-6,1,-6,1,6,-1,-6,1,-6]
private theorem k601_4 : ClosedSkeleton12 w601_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_5 : List Int := [6,1,1,6,1,-6,1,6,-1,-6,1,-6]
private theorem k601_5 : ClosedSkeleton12 w601_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_6 : List Int := [-1,-6,-1,-1,-6,-6,1,6,-1,-6,1,-6]
private theorem k601_6 : ClosedSkeleton12 w601_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_7 : List Int := [-1,-1,-1,-6,-6,-6,1,6,-1,-6,1,-6]
private theorem k601_7 : ClosedSkeleton12 w601_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_8 : List Int := [1,1,1,-6,-6,-6,1,6,-1,-6,1,-6]
private theorem k601_8 : ClosedSkeleton12 w601_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_9 : List Int := [6,6,-1,-1,-1,6,1,6,-1,-6,1,-6]
private theorem k601_9 : ClosedSkeleton12 w601_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w601_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w601_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_9 28 (by decide +kernel))
private def w601_10 : List Int := [-1,6,6,-1,-1,6,1,6,-1,-6,1,-6]
private theorem k601_10 : ClosedSkeleton12 w601_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_11 : List Int := [6,6,1,1,1,6,1,6,-1,-6,1,-6]
private theorem k601_11 : ClosedSkeleton12 w601_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w601_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w601_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_11 28 (by decide +kernel))
private def w601_12 : List Int := [1,1,6,6,1,6,1,6,-1,-6,1,-6]
private theorem k601_12 : ClosedSkeleton12 w601_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_13 : List Int := [6,-1,-6,1,6,6,1,6,-1,-6,1,-6]
private theorem k601_13 : ClosedSkeleton12 w601_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_14 : List Int := [6,-1,6,1,6,6,1,6,-1,-6,1,-6]
private theorem k601_14 : ClosedSkeleton12 w601_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_15 : List Int := [-1,-1,-1,6,6,6,1,6,-1,-6,1,-6]
private theorem k601_15 : ClosedSkeleton12 w601_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_16 : List Int := [1,1,1,6,6,6,1,6,-1,-6,1,-6]
private theorem k601_16 : ClosedSkeleton12 w601_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket601 : List (List Int) := [w601_0,w601_1,w601_2,w601_3,w601_4,w601_5,w601_6,w601_7,w601_8,w601_9,w601_10,w601_11,w601_12,w601_13,w601_14,w601_15,w601_16]
private theorem cov601 : dfaShardWords suffix601 6 = bucket601 := by decide +kernel
theorem close601 (v : List Int) (hv : v ∈ dfaShardWords suffix601 6) : ClosedSkeleton12 v := by
  rw [cov601] at hv
  simp only [bucket601,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k601_0
  · exact hv.symm ▸ k601_1
  · exact hv.symm ▸ k601_2
  · exact hv.symm ▸ k601_3
  · exact hv.symm ▸ k601_4
  · exact hv.symm ▸ k601_5
  · exact hv.symm ▸ k601_6
  · exact hv.symm ▸ k601_7
  · exact hv.symm ▸ k601_8
  · exact hv.symm ▸ k601_9
  · exact hv.symm ▸ k601_10
  · exact hv.symm ▸ k601_11
  · exact hv.symm ▸ k601_12
  · exact hv.symm ▸ k601_13
  · exact hv.symm ▸ k601_14
  · exact hv.symm ▸ k601_15
  · exact hv.symm ▸ k601_16
#print axioms close601
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix602 : List Int := [6,6,-1,-6,1,-6]
private def w602_0 : List Int := [-1,-1,-6,-1,-1,-1,6,6,-1,-6,1,-6]
private theorem k602_0 : ClosedSkeleton12 w602_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_1 : List Int := [1,1,1,1,-6,-1,6,6,-1,-6,1,-6]
private theorem k602_1 : ClosedSkeleton12 w602_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_2 : List Int := [-1,-1,-6,1,1,1,6,6,-1,-6,1,-6]
private theorem k602_2 : ClosedSkeleton12 w602_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_3 : List Int := [1,1,1,1,-6,1,6,6,-1,-6,1,-6]
private theorem k602_3 : ClosedSkeleton12 w602_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 28 (by decide +kernel))
private def w602_4 : List Int := [1,6,-1,-1,-1,6,6,6,-1,-6,1,-6]
private theorem k602_4 : ClosedSkeleton12 w602_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_5 : List Int := [-6,-6,1,6,-1,6,6,6,-1,-6,1,-6]
private theorem k602_5 : ClosedSkeleton12 w602_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_6 : List Int := [1,6,1,1,1,6,6,6,-1,-6,1,-6]
private theorem k602_6 : ClosedSkeleton12 w602_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_7 : List Int := [6,1,6,1,1,6,6,6,-1,-6,1,-6]
private theorem k602_7 : ClosedSkeleton12 w602_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_8 : List Int := [-6,-6,-6,1,6,6,6,6,-1,-6,1,-6]
private theorem k602_8 : ClosedSkeleton12 w602_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_9 : List Int := [6,6,6,1,6,6,6,6,-1,-6,1,-6]
private theorem k602_9 : ClosedSkeleton12 w602_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w602_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_9 28 (by decide +kernel))
private def w602_10 : List Int := [1,-6,-1,6,6,6,6,6,-1,-6,1,-6]
private theorem k602_10 : ClosedSkeleton12 w602_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w602_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_10 28 (by decide +kernel))
private def w602_11 : List Int := [1,-6,1,6,6,6,6,6,-1,-6,1,-6]
private theorem k602_11 : ClosedSkeleton12 w602_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket602 : List (List Int) := [w602_0,w602_1,w602_2,w602_3,w602_4,w602_5,w602_6,w602_7,w602_8,w602_9,w602_10,w602_11]
private theorem cov602 : dfaShardWords suffix602 6 = bucket602 := by decide +kernel
theorem close602 (v : List Int) (hv : v ∈ dfaShardWords suffix602 6) : ClosedSkeleton12 v := by
  rw [cov602] at hv
  simp only [bucket602,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k602_0
  · exact hv.symm ▸ k602_1
  · exact hv.symm ▸ k602_2
  · exact hv.symm ▸ k602_3
  · exact hv.symm ▸ k602_4
  · exact hv.symm ▸ k602_5
  · exact hv.symm ▸ k602_6
  · exact hv.symm ▸ k602_7
  · exact hv.symm ▸ k602_8
  · exact hv.symm ▸ k602_9
  · exact hv.symm ▸ k602_10
  · exact hv.symm ▸ k602_11
#print axioms close602
end AK3.Cost13.Batch
