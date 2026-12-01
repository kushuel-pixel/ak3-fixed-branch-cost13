import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix107 : List Int := [6,6,6,-1,-6,-1]
private def w107_0 : List Int := [6,6,6,6,-1,-1,6,6,6,-1,-6,-1]
private theorem k107_0 : ClosedSkeleton12 w107_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_1 : List Int := [-6,-6,-1,-6,-6,-1,6,6,6,-1,-6,-1]
private theorem k107_1 : ClosedSkeleton12 w107_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_2 : List Int := [-6,-6,-1,6,6,-1,6,6,6,-1,-6,-1]
private theorem k107_2 : ClosedSkeleton12 w107_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_3 : List Int := [-6,-6,1,1,1,1,6,6,6,-1,-6,-1]
private theorem k107_3 : ClosedSkeleton12 w107_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_4 : List Int := [6,1,1,-6,1,1,6,6,6,-1,-6,-1]
private theorem k107_4 : ClosedSkeleton12 w107_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w107_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w107_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w107_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w107_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w107_4 28 (by decide +kernel))
private def w107_5 : List Int := [6,1,1,6,1,1,6,6,6,-1,-6,-1]
private theorem k107_5 : ClosedSkeleton12 w107_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_6 : List Int := [-1,-6,-1,-1,-6,1,6,6,6,-1,-6,-1]
private theorem k107_6 : ClosedSkeleton12 w107_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_7 : List Int := [-1,-1,-1,-6,-6,1,6,6,6,-1,-6,-1]
private theorem k107_7 : ClosedSkeleton12 w107_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_8 : List Int := [1,1,1,-6,-6,1,6,6,6,-1,-6,-1]
private theorem k107_8 : ClosedSkeleton12 w107_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_9 : List Int := [-6,-1,6,1,6,1,6,6,6,-1,-6,-1]
private theorem k107_9 : ClosedSkeleton12 w107_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_10 : List Int := [-1,6,-1,-6,-1,6,6,6,6,-1,-6,-1]
private theorem k107_10 : ClosedSkeleton12 w107_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_11 : List Int := [1,6,-1,6,-1,6,6,6,6,-1,-6,-1]
private theorem k107_11 : ClosedSkeleton12 w107_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w107_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w107_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w107_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w107_11 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w107_11 28 (by decide +kernel))
private def w107_12 : List Int := [-1,-6,-1,-6,1,6,6,6,6,-1,-6,-1]
private theorem k107_12 : ClosedSkeleton12 w107_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_13 : List Int := [-6,1,6,6,1,6,6,6,6,-1,-6,-1]
private theorem k107_13 : ClosedSkeleton12 w107_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_14 : List Int := [1,-6,-6,1,6,6,6,6,6,-1,-6,-1]
private theorem k107_14 : ClosedSkeleton12 w107_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w107_15 : List Int := [6,-1,-1,6,6,6,6,6,6,-1,-6,-1]
private theorem k107_15 : ClosedSkeleton12 w107_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket107 : List (List Int) := [w107_0,w107_1,w107_2,w107_3,w107_4,w107_5,w107_6,w107_7,w107_8,w107_9,w107_10,w107_11,w107_12,w107_13,w107_14,w107_15]
private theorem cov107 : dfaShardWords suffix107 6 = bucket107 := by decide +kernel
theorem close107 (v : List Int) (hv : v ∈ dfaShardWords suffix107 6) : ClosedSkeleton12 v := by
  rw [cov107] at hv
  simp only [bucket107,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k107_0
  · exact hv.symm ▸ k107_1
  · exact hv.symm ▸ k107_2
  · exact hv.symm ▸ k107_3
  · exact hv.symm ▸ k107_4
  · exact hv.symm ▸ k107_5
  · exact hv.symm ▸ k107_6
  · exact hv.symm ▸ k107_7
  · exact hv.symm ▸ k107_8
  · exact hv.symm ▸ k107_9
  · exact hv.symm ▸ k107_10
  · exact hv.symm ▸ k107_11
  · exact hv.symm ▸ k107_12
  · exact hv.symm ▸ k107_13
  · exact hv.symm ▸ k107_14
  · exact hv.symm ▸ k107_15
#print axioms close107
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix108 : List Int := [1,1,1,1,-6,-1]
private def w108_0 : List Int := [6,1,1,1,1,1,1,1,1,1,-6,-1]
private theorem k108_0 : ClosedSkeleton12 w108_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_1 : List Int := [-1,-6,1,-6,1,1,1,1,1,1,-6,-1]
private theorem k108_1 : ClosedSkeleton12 w108_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_2 : List Int := [1,-6,-6,1,-6,1,1,1,1,1,-6,-1]
private theorem k108_2 : ClosedSkeleton12 w108_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_3 : List Int := [-1,-1,-1,6,-1,-6,1,1,1,1,-6,-1]
private theorem k108_3 : ClosedSkeleton12 w108_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_4 : List Int := [1,1,1,6,-1,-6,1,1,1,1,-6,-1]
private theorem k108_4 : ClosedSkeleton12 w108_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_5 : List Int := [6,-1,-6,-6,-6,-6,1,1,1,1,-6,-1]
private theorem k108_5 : ClosedSkeleton12 w108_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_6 : List Int := [-1,-1,-1,6,-1,6,1,1,1,1,-6,-1]
private theorem k108_6 : ClosedSkeleton12 w108_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_7 : List Int := [1,1,1,6,-1,6,1,1,1,1,-6,-1]
private theorem k108_7 : ClosedSkeleton12 w108_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_8 : List Int := [6,-1,6,6,6,6,1,1,1,1,-6,-1]
private theorem k108_8 : ClosedSkeleton12 w108_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w108_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w108_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w108_8 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w108_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w108_8 28 (by decide +kernel))
def bucket108 : List (List Int) := [w108_0,w108_1,w108_2,w108_3,w108_4,w108_5,w108_6,w108_7,w108_8]
private theorem cov108 : dfaShardWords suffix108 6 = bucket108 := by decide +kernel
theorem close108 (v : List Int) (hv : v ∈ dfaShardWords suffix108 6) : ClosedSkeleton12 v := by
  rw [cov108] at hv
  simp only [bucket108,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k108_0
  · exact hv.symm ▸ k108_1
  · exact hv.symm ▸ k108_2
  · exact hv.symm ▸ k108_3
  · exact hv.symm ▸ k108_4
  · exact hv.symm ▸ k108_5
  · exact hv.symm ▸ k108_6
  · exact hv.symm ▸ k108_7
  · exact hv.symm ▸ k108_8
#print axioms close108
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix109 : List Int := [-6,1,1,1,-6,-1]
private def w109_0 : List Int := [1,1,6,6,-1,-1,-6,1,1,1,-6,-1]
private theorem k109_0 : ClosedSkeleton12 w109_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w109_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w109_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w109_0 28 (by decide +kernel))
private def w109_1 : List Int := [-6,1,6,-1,-6,-1,-6,1,1,1,-6,-1]
private theorem k109_1 : ClosedSkeleton12 w109_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_2 : List Int := [-6,1,6,1,-6,-1,-6,1,1,1,-6,-1]
private theorem k109_2 : ClosedSkeleton12 w109_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_3 : List Int := [6,1,-6,-1,6,-1,-6,1,1,1,-6,-1]
private theorem k109_3 : ClosedSkeleton12 w109_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_4 : List Int := [-1,-6,-6,-6,-6,1,-6,1,1,1,-6,-1]
private theorem k109_4 : ClosedSkeleton12 w109_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_5 : List Int := [1,-6,-1,6,-1,-6,-6,1,1,1,-6,-1]
private theorem k109_5 : ClosedSkeleton12 w109_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_6 : List Int := [1,-6,1,6,-1,-6,-6,1,1,1,-6,-1]
private theorem k109_6 : ClosedSkeleton12 w109_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_7 : List Int := [-6,-1,-6,-6,1,-6,-6,1,1,1,-6,-1]
private theorem k109_7 : ClosedSkeleton12 w109_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w109_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 28 (by decide +kernel))
def bucket109 : List (List Int) := [w109_0,w109_1,w109_2,w109_3,w109_4,w109_5,w109_6,w109_7]
private theorem cov109 : dfaShardWords suffix109 6 = bucket109 := by decide +kernel
theorem close109 (v : List Int) (hv : v ∈ dfaShardWords suffix109 6) : ClosedSkeleton12 v := by
  rw [cov109] at hv
  simp only [bucket109,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k109_0
  · exact hv.symm ▸ k109_1
  · exact hv.symm ▸ k109_2
  · exact hv.symm ▸ k109_3
  · exact hv.symm ▸ k109_4
  · exact hv.symm ▸ k109_5
  · exact hv.symm ▸ k109_6
  · exact hv.symm ▸ k109_7
#print axioms close109
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix110 : List Int := [6,1,1,1,-6,-1]
private def w110_0 : List Int := [-1,-1,-1,-1,-1,-1,6,1,1,1,-6,-1]
private theorem k110_0 : ClosedSkeleton12 w110_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_1 : List Int := [-6,1,1,6,-1,-1,6,1,1,1,-6,-1]
private theorem k110_1 : ClosedSkeleton12 w110_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_2 : List Int := [6,1,6,-1,-6,-1,6,1,1,1,-6,-1]
private theorem k110_2 : ClosedSkeleton12 w110_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_3 : List Int := [1,-6,-1,-1,6,-1,6,1,1,1,-6,-1]
private theorem k110_3 : ClosedSkeleton12 w110_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w110_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w110_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w110_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w110_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w110_3 28 (by decide +kernel))
private def w110_4 : List Int := [1,-6,1,1,6,-1,6,1,1,1,-6,-1]
private theorem k110_4 : ClosedSkeleton12 w110_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_5 : List Int := [1,1,1,1,1,1,6,1,1,1,-6,-1]
private theorem k110_5 : ClosedSkeleton12 w110_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_6 : List Int := [6,6,-1,-6,-6,1,6,1,1,1,-6,-1]
private theorem k110_6 : ClosedSkeleton12 w110_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_7 : List Int := [1,1,-6,-1,-1,6,6,1,1,1,-6,-1]
private theorem k110_7 : ClosedSkeleton12 w110_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_8 : List Int := [6,6,6,6,6,6,6,1,1,1,-6,-1]
private theorem k110_8 : ClosedSkeleton12 w110_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket110 : List (List Int) := [w110_0,w110_1,w110_2,w110_3,w110_4,w110_5,w110_6,w110_7,w110_8]
private theorem cov110 : dfaShardWords suffix110 6 = bucket110 := by decide +kernel
theorem close110 (v : List Int) (hv : v ∈ dfaShardWords suffix110 6) : ClosedSkeleton12 v := by
  rw [cov110] at hv
  simp only [bucket110,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k110_0
  · exact hv.symm ▸ k110_1
  · exact hv.symm ▸ k110_2
  · exact hv.symm ▸ k110_3
  · exact hv.symm ▸ k110_4
  · exact hv.symm ▸ k110_5
  · exact hv.symm ▸ k110_6
  · exact hv.symm ▸ k110_7
  · exact hv.symm ▸ k110_8
#print axioms close110
end AK3.Cost13.Batch
