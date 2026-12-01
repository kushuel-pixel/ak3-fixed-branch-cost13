import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix71 : List Int := [6,6,1,6,-1,-1]
private def w71_0 : List Int := [6,6,-1,-6,-6,-1,6,6,1,6,-1,-1]
private theorem k71_0 : ClosedSkeleton12 w71_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_1 : List Int := [-6,1,1,6,1,1,6,6,1,6,-1,-1]
private theorem k71_1 : ClosedSkeleton12 w71_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_2 : List Int := [6,-1,-6,1,-6,1,6,6,1,6,-1,-1]
private theorem k71_2 : ClosedSkeleton12 w71_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_3 : List Int := [6,-1,6,1,-6,1,6,6,1,6,-1,-1]
private theorem k71_3 : ClosedSkeleton12 w71_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_4 : List Int := [-1,-6,-1,-1,6,1,6,6,1,6,-1,-1]
private theorem k71_4 : ClosedSkeleton12 w71_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_5 : List Int := [-1,-1,-6,-1,-1,6,6,6,1,6,-1,-1]
private theorem k71_5 : ClosedSkeleton12 w71_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w71_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 28 (by decide +kernel))
private def w71_6 : List Int := [-1,-1,-6,1,1,6,6,6,1,6,-1,-1]
private theorem k71_6 : ClosedSkeleton12 w71_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w71_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w71_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_6 28 (by decide +kernel))
def bucket71 : List (List Int) := [w71_0,w71_1,w71_2,w71_3,w71_4,w71_5,w71_6]
private theorem cov71 : dfaShardWords suffix71 6 = bucket71 := by decide +kernel
theorem close71 (v : List Int) (hv : v ∈ dfaShardWords suffix71 6) : ClosedSkeleton12 v := by
  rw [cov71] at hv
  simp only [bucket71,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k71_0
  · exact hv.symm ▸ k71_1
  · exact hv.symm ▸ k71_2
  · exact hv.symm ▸ k71_3
  · exact hv.symm ▸ k71_4
  · exact hv.symm ▸ k71_5
  · exact hv.symm ▸ k71_6
#print axioms close71
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix72 : List Int := [-1,-1,6,6,-1,-1]
private def w72_0 : List Int := [1,6,-1,-1,-1,-1,-1,-1,6,6,-1,-1]
private theorem k72_0 : ClosedSkeleton12 w72_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_1 : List Int := [-6,-6,1,6,-1,-1,-1,-1,6,6,-1,-1]
private theorem k72_1 : ClosedSkeleton12 w72_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,-1,6,6,-1,-1]
private theorem k72_2 : ClosedSkeleton12 w72_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_3 : List Int := [-1,-1,-6,1,-6,-1,-1,-1,6,6,-1,-1]
private theorem k72_3 : ClosedSkeleton12 w72_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_4 : List Int := [-6,-6,-6,1,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_4 : ClosedSkeleton12 w72_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_5 : List Int := [6,6,6,1,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_5 : ClosedSkeleton12 w72_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_6 : List Int := [1,-6,-1,6,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_6 : ClosedSkeleton12 w72_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_6 28 (by decide +kernel))
private def w72_7 : List Int := [1,-6,1,6,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_7 : ClosedSkeleton12 w72_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,-1,6,6,-1,-1]
private theorem k72_8 : ClosedSkeleton12 w72_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w72_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 28 (by decide +kernel))
private def w72_9 : List Int := [6,-1,-1,-6,1,-6,-1,-1,6,6,-1,-1]
private theorem k72_9 : ClosedSkeleton12 w72_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,-1,6,6,-1,-1]
private theorem k72_10 : ClosedSkeleton12 w72_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_11 : List Int := [-1,6,1,1,-6,-6,-1,-1,6,6,-1,-1]
private theorem k72_11 : ClosedSkeleton12 w72_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_12 : List Int := [-6,1,1,-6,-1,6,-1,-1,6,6,-1,-1]
private theorem k72_12 : ClosedSkeleton12 w72_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_13 : List Int := [1,1,-6,-6,-1,6,-1,-1,6,6,-1,-1]
private theorem k72_13 : ClosedSkeleton12 w72_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w72_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_13 28 (by decide +kernel))
private def w72_14 : List Int := [-1,-6,-6,1,1,6,-1,-1,6,6,-1,-1]
private theorem k72_14 : ClosedSkeleton12 w72_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_15 : List Int := [-6,1,-6,-1,6,6,-1,-1,6,6,-1,-1]
private theorem k72_15 : ClosedSkeleton12 w72_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_15 28 (by decide +kernel))
private def w72_16 : List Int := [6,1,-6,1,6,6,-1,-1,6,6,-1,-1]
private theorem k72_16 : ClosedSkeleton12 w72_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket72 : List (List Int) := [w72_0,w72_1,w72_2,w72_3,w72_4,w72_5,w72_6,w72_7,w72_8,w72_9,w72_10,w72_11,w72_12,w72_13,w72_14,w72_15,w72_16]
private theorem cov72 : dfaShardWords suffix72 6 = bucket72 := by decide +kernel
theorem close72 (v : List Int) (hv : v ∈ dfaShardWords suffix72 6) : ClosedSkeleton12 v := by
  rw [cov72] at hv
  simp only [bucket72,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k72_0
  · exact hv.symm ▸ k72_1
  · exact hv.symm ▸ k72_2
  · exact hv.symm ▸ k72_3
  · exact hv.symm ▸ k72_4
  · exact hv.symm ▸ k72_5
  · exact hv.symm ▸ k72_6
  · exact hv.symm ▸ k72_7
  · exact hv.symm ▸ k72_8
  · exact hv.symm ▸ k72_9
  · exact hv.symm ▸ k72_10
  · exact hv.symm ▸ k72_11
  · exact hv.symm ▸ k72_12
  · exact hv.symm ▸ k72_13
  · exact hv.symm ▸ k72_14
  · exact hv.symm ▸ k72_15
  · exact hv.symm ▸ k72_16
#print axioms close72
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix73 : List Int := [-6,-1,6,6,-1,-1]
private def w73_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,-1,6,6,-1,-1]
private theorem k73_0 : ClosedSkeleton12 w73_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_1 : List Int := [-6,1,6,6,-1,-1,-6,-1,6,6,-1,-1]
private theorem k73_1 : ClosedSkeleton12 w73_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,-1,6,6,-1,-1]
private theorem k73_2 : ClosedSkeleton12 w73_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_3 : List Int := [1,-6,-6,-1,6,-1,-6,-1,6,6,-1,-1]
private theorem k73_3 : ClosedSkeleton12 w73_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_4 : List Int := [-1,6,-1,-6,1,1,-6,-1,6,6,-1,-1]
private theorem k73_4 : ClosedSkeleton12 w73_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w73_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w73_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w73_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_4 28 (by decide +kernel))
private def w73_5 : List Int := [1,6,-1,6,1,1,-6,-1,6,6,-1,-1]
private theorem k73_5 : ClosedSkeleton12 w73_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_6 : List Int := [6,6,-1,-1,-6,1,-6,-1,6,6,-1,-1]
private theorem k73_6 : ClosedSkeleton12 w73_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_7 : List Int := [-1,6,6,-1,-6,1,-6,-1,6,6,-1,-1]
private theorem k73_7 : ClosedSkeleton12 w73_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_8 : List Int := [-6,-1,-1,6,6,1,-6,-1,6,6,-1,-1]
private theorem k73_8 : ClosedSkeleton12 w73_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,-1,6,6,-1,-1]
private theorem k73_9 : ClosedSkeleton12 w73_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w73_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w73_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w73_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w73_9 28 (by decide +kernel))
private def w73_10 : List Int := [-6,-6,-1,6,-1,-6,-6,-1,6,6,-1,-1]
private theorem k73_10 : ClosedSkeleton12 w73_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_11 : List Int := [6,-1,-6,1,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_11 : ClosedSkeleton12 w73_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_12 : List Int := [6,-1,6,1,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_12 : ClosedSkeleton12 w73_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_13 : List Int := [-1,-1,-1,6,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_13 : ClosedSkeleton12 w73_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_14 : List Int := [1,1,1,6,1,-6,-6,-1,6,6,-1,-1]
private theorem k73_14 : ClosedSkeleton12 w73_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_15 : List Int := [-1,-1,6,1,-6,-6,-6,-1,6,6,-1,-1]
private theorem k73_15 : ClosedSkeleton12 w73_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w73_16 : List Int := [6,1,-6,-6,-6,-6,-6,-1,6,6,-1,-1]
private theorem k73_16 : ClosedSkeleton12 w73_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket73 : List (List Int) := [w73_0,w73_1,w73_2,w73_3,w73_4,w73_5,w73_6,w73_7,w73_8,w73_9,w73_10,w73_11,w73_12,w73_13,w73_14,w73_15,w73_16]
private theorem cov73 : dfaShardWords suffix73 6 = bucket73 := by decide +kernel
theorem close73 (v : List Int) (hv : v ∈ dfaShardWords suffix73 6) : ClosedSkeleton12 v := by
  rw [cov73] at hv
  simp only [bucket73,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k73_0
  · exact hv.symm ▸ k73_1
  · exact hv.symm ▸ k73_2
  · exact hv.symm ▸ k73_3
  · exact hv.symm ▸ k73_4
  · exact hv.symm ▸ k73_5
  · exact hv.symm ▸ k73_6
  · exact hv.symm ▸ k73_7
  · exact hv.symm ▸ k73_8
  · exact hv.symm ▸ k73_9
  · exact hv.symm ▸ k73_10
  · exact hv.symm ▸ k73_11
  · exact hv.symm ▸ k73_12
  · exact hv.symm ▸ k73_13
  · exact hv.symm ▸ k73_14
  · exact hv.symm ▸ k73_15
  · exact hv.symm ▸ k73_16
#print axioms close73
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix74 : List Int := [6,-1,6,6,-1,-1]
private def w74_0 : List Int := [6,-1,-1,-1,-1,-1,6,-1,6,6,-1,-1]
private theorem k74_0 : ClosedSkeleton12 w74_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_1 : List Int := [-1,-6,1,-6,-1,-1,6,-1,6,6,-1,-1]
private theorem k74_1 : ClosedSkeleton12 w74_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w74_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_1 28 (by decide +kernel))
private def w74_2 : List Int := [-6,-6,1,1,-6,-1,6,-1,6,6,-1,-1]
private theorem k74_2 : ClosedSkeleton12 w74_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_3 : List Int := [6,1,1,-6,-6,-1,6,-1,6,6,-1,-1]
private theorem k74_3 : ClosedSkeleton12 w74_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_4 : List Int := [-6,-6,1,1,6,-1,6,-1,6,6,-1,-1]
private theorem k74_4 : ClosedSkeleton12 w74_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_5 : List Int := [6,1,1,6,6,-1,6,-1,6,6,-1,-1]
private theorem k74_5 : ClosedSkeleton12 w74_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_6 : List Int := [6,-1,-6,-6,1,1,6,-1,6,6,-1,-1]
private theorem k74_6 : ClosedSkeleton12 w74_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_7 : List Int := [6,-1,6,6,1,1,6,-1,6,6,-1,-1]
private theorem k74_7 : ClosedSkeleton12 w74_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_8 : List Int := [-1,6,6,1,-6,1,6,-1,6,6,-1,-1]
private theorem k74_8 : ClosedSkeleton12 w74_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_9 : List Int := [-6,-6,-6,-6,-6,1,6,-1,6,6,-1,-1]
private theorem k74_9 : ClosedSkeleton12 w74_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_10 : List Int := [-6,1,-6,-1,-1,6,6,-1,6,6,-1,-1]
private theorem k74_10 : ClosedSkeleton12 w74_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_10 28 (by decide +kernel))
private def w74_11 : List Int := [6,6,1,-6,1,6,6,-1,6,6,-1,-1]
private theorem k74_11 : ClosedSkeleton12 w74_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_12 : List Int := [-1,-1,6,1,6,6,6,-1,6,6,-1,-1]
private theorem k74_12 : ClosedSkeleton12 w74_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket74 : List (List Int) := [w74_0,w74_1,w74_2,w74_3,w74_4,w74_5,w74_6,w74_7,w74_8,w74_9,w74_10,w74_11,w74_12]
private theorem cov74 : dfaShardWords suffix74 6 = bucket74 := by decide +kernel
theorem close74 (v : List Int) (hv : v ∈ dfaShardWords suffix74 6) : ClosedSkeleton12 v := by
  rw [cov74] at hv
  simp only [bucket74,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k74_0
  · exact hv.symm ▸ k74_1
  · exact hv.symm ▸ k74_2
  · exact hv.symm ▸ k74_3
  · exact hv.symm ▸ k74_4
  · exact hv.symm ▸ k74_5
  · exact hv.symm ▸ k74_6
  · exact hv.symm ▸ k74_7
  · exact hv.symm ▸ k74_8
  · exact hv.symm ▸ k74_9
  · exact hv.symm ▸ k74_10
  · exact hv.symm ▸ k74_11
  · exact hv.symm ▸ k74_12
#print axioms close74
end AK3.Cost13.Batch
