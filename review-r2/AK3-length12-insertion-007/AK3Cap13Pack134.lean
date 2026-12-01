import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix539 : List Int := [-6,-6,-6,-6,-1,-6]
private def w539_0 : List Int := [-6,1,1,-6,-1,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_0 : ClosedSkeleton12 w539_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_1 : List Int := [1,1,-6,-6,-1,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_1 : ClosedSkeleton12 w539_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w539_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 28 (by decide +kernel))
private def w539_2 : List Int := [1,6,1,1,-6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_2 : ClosedSkeleton12 w539_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w539_2 4 gates3 roots3) links3 = false
    have hp : readPairs w539_2 4 gates3 roots3 = [(code 41,code 56),(code 4,code 47),(code 13,code 9),(code 41,code 13),(code 57,code 15),(code 42,code 5),(code 59,code 45),(code 39,code 8),(code 43,code 29),(code 59,code 43),(code 23,code 15),(code 18,code 51),(code 11,code 20),(code 19,code 53),(code 30,code 49),(code 11,code 30),(code 44,code 15),(code 16,code 22)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w539_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_2 28 (by decide +kernel))
private def w539_3 : List Int := [6,1,6,1,-6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_3 : ClosedSkeleton12 w539_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_4 : List Int := [-6,1,-6,-1,6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_4 : ClosedSkeleton12 w539_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w539_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w539_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_4 28 (by decide +kernel))
private def w539_5 : List Int := [6,1,-6,1,6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_5 : ClosedSkeleton12 w539_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_6 : List Int := [6,6,-1,6,6,1,-6,-6,-6,-6,-1,-6]
private theorem k539_6 : ClosedSkeleton12 w539_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_7 : List Int := [-1,6,6,6,6,1,-6,-6,-6,-6,-1,-6]
private theorem k539_7 : ClosedSkeleton12 w539_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_8 : List Int := [1,1,6,-1,-1,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_8 : ClosedSkeleton12 w539_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w539_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 28 (by decide +kernel))
private def w539_9 : List Int := [1,6,-1,-6,-1,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_9 : ClosedSkeleton12 w539_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w539_9,4) (by decide)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w539_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w539_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_9 28 (by decide +kernel))
private def w539_10 : List Int := [-6,-1,6,6,1,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_10 : ClosedSkeleton12 w539_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_11 : List Int := [-1,-6,-6,1,-6,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_11 : ClosedSkeleton12 w539_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket539 : List (List Int) := [w539_0,w539_1,w539_2,w539_3,w539_4,w539_5,w539_6,w539_7,w539_8,w539_9,w539_10,w539_11]
private theorem cov539 : dfaShardWords suffix539 6 = bucket539 := by decide +kernel
theorem close539 (v : List Int) (hv : v ∈ dfaShardWords suffix539 6) : ClosedSkeleton12 v := by
  rw [cov539] at hv
  simp only [bucket539,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k539_0
  · exact hv.symm ▸ k539_1
  · exact hv.symm ▸ k539_2
  · exact hv.symm ▸ k539_3
  · exact hv.symm ▸ k539_4
  · exact hv.symm ▸ k539_5
  · exact hv.symm ▸ k539_6
  · exact hv.symm ▸ k539_7
  · exact hv.symm ▸ k539_8
  · exact hv.symm ▸ k539_9
  · exact hv.symm ▸ k539_10
  · exact hv.symm ▸ k539_11
#print axioms close539
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix540 : List Int := [-1,-1,-1,6,-1,-6]
private def w540_0 : List Int := [-6,-1,6,6,-1,-1,-1,-1,-1,6,-1,-6]
private theorem k540_0 : ClosedSkeleton12 w540_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_1 : List Int := [1,-6,-6,-1,-6,-1,-1,-1,-1,6,-1,-6]
private theorem k540_1 : ClosedSkeleton12 w540_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_1 28 (by decide +kernel))
private def w540_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,-1,-1,6,-1,-6]
private theorem k540_2 : ClosedSkeleton12 w540_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_3 : List Int := [6,6,-1,-6,1,-6,-1,-1,-1,6,-1,-6]
private theorem k540_3 : ClosedSkeleton12 w540_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_3 28 (by decide +kernel))
private def w540_4 : List Int := [1,1,6,1,-6,-6,-1,-1,-1,6,-1,-6]
private theorem k540_4 : ClosedSkeleton12 w540_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_5 : List Int := [-1,6,1,-6,-6,-6,-1,-1,-1,6,-1,-6]
private theorem k540_5 : ClosedSkeleton12 w540_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_6 : List Int := [-6,-1,-6,-1,-1,6,-1,-1,-1,6,-1,-6]
private theorem k540_6 : ClosedSkeleton12 w540_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_7 : List Int := [6,6,-1,-6,1,6,-1,-1,-1,6,-1,-6]
private theorem k540_7 : ClosedSkeleton12 w540_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_8 : List Int := [1,1,6,1,6,6,-1,-1,-1,6,-1,-6]
private theorem k540_8 : ClosedSkeleton12 w540_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_9 : List Int := [-1,6,1,6,6,6,-1,-1,-1,6,-1,-6]
private theorem k540_9 : ClosedSkeleton12 w540_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket540 : List (List Int) := [w540_0,w540_1,w540_2,w540_3,w540_4,w540_5,w540_6,w540_7,w540_8,w540_9]
private theorem cov540 : dfaShardWords suffix540 6 = bucket540 := by decide +kernel
theorem close540 (v : List Int) (hv : v ∈ dfaShardWords suffix540 6) : ClosedSkeleton12 v := by
  rw [cov540] at hv
  simp only [bucket540,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k540_0
  · exact hv.symm ▸ k540_1
  · exact hv.symm ▸ k540_2
  · exact hv.symm ▸ k540_3
  · exact hv.symm ▸ k540_4
  · exact hv.symm ▸ k540_5
  · exact hv.symm ▸ k540_6
  · exact hv.symm ▸ k540_7
  · exact hv.symm ▸ k540_8
  · exact hv.symm ▸ k540_9
#print axioms close540
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix541 : List Int := [-6,-1,-1,6,-1,-6]
private def w541_0 : List Int := [6,6,-1,-1,-1,-1,-6,-1,-1,6,-1,-6]
private theorem k541_0 : ClosedSkeleton12 w541_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_1 : List Int := [-1,6,6,-1,-1,-1,-6,-1,-1,6,-1,-6]
private theorem k541_1 : ClosedSkeleton12 w541_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w541_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_1 28 (by decide +kernel))
private def w541_2 : List Int := [-6,-1,6,1,-6,-1,-6,-1,-1,6,-1,-6]
private theorem k541_2 : ClosedSkeleton12 w541_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_3 : List Int := [6,-1,-6,1,6,-1,-6,-1,-1,6,-1,-6]
private theorem k541_3 : ClosedSkeleton12 w541_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_4 : List Int := [6,-1,6,1,6,-1,-6,-1,-1,6,-1,-6]
private theorem k541_4 : ClosedSkeleton12 w541_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_5 : List Int := [-1,-1,-1,6,6,-1,-6,-1,-1,6,-1,-6]
private theorem k541_5 : ClosedSkeleton12 w541_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_5 28 (by decide +kernel))
private def w541_6 : List Int := [1,1,1,6,6,-1,-6,-1,-1,6,-1,-6]
private theorem k541_6 : ClosedSkeleton12 w541_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_7 : List Int := [-1,6,6,1,1,1,-6,-1,-1,6,-1,-6]
private theorem k541_7 : ClosedSkeleton12 w541_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_8 : List Int := [-6,-6,-6,-6,1,1,-6,-1,-1,6,-1,-6]
private theorem k541_8 : ClosedSkeleton12 w541_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w541_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_8 28 (by decide +kernel))
private def w541_9 : List Int := [-6,1,6,-1,-6,1,-6,-1,-1,6,-1,-6]
private theorem k541_9 : ClosedSkeleton12 w541_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_9 28 (by decide +kernel))
private def w541_10 : List Int := [-6,1,6,1,-6,1,-6,-1,-1,6,-1,-6]
private theorem k541_10 : ClosedSkeleton12 w541_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w541_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_10 28 (by decide +kernel))
private def w541_11 : List Int := [6,1,-6,-1,6,1,-6,-1,-1,6,-1,-6]
private theorem k541_11 : ClosedSkeleton12 w541_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_12 : List Int := [-1,-6,1,6,-1,-6,-6,-1,-1,6,-1,-6]
private theorem k541_12 : ClosedSkeleton12 w541_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w541_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_12 28 (by decide +kernel))
private def w541_13 : List Int := [-6,-6,-6,1,1,-6,-6,-1,-1,6,-1,-6]
private theorem k541_13 : ClosedSkeleton12 w541_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_14 : List Int := [6,6,6,1,1,-6,-6,-1,-1,6,-1,-6]
private theorem k541_14 : ClosedSkeleton12 w541_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_14 28 (by decide +kernel))
private def w541_15 : List Int := [1,-6,-1,6,1,-6,-6,-1,-1,6,-1,-6]
private theorem k541_15 : ClosedSkeleton12 w541_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_16 : List Int := [1,-6,1,6,1,-6,-6,-1,-1,6,-1,-6]
private theorem k541_16 : ClosedSkeleton12 w541_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_17 : List Int := [-6,1,1,-6,-6,-6,-6,-1,-1,6,-1,-6]
private theorem k541_17 : ClosedSkeleton12 w541_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w541_18 : List Int := [1,1,-6,-6,-6,-6,-6,-1,-1,6,-1,-6]
private theorem k541_18 : ClosedSkeleton12 w541_18 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_18 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w541_18 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_18 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w541_18 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w541_18 28 gates3 roots3) links3 (by decide +kernel)))
def bucket541 : List (List Int) := [w541_0,w541_1,w541_2,w541_3,w541_4,w541_5,w541_6,w541_7,w541_8,w541_9,w541_10,w541_11,w541_12,w541_13,w541_14,w541_15,w541_16,w541_17,w541_18]
private theorem cov541 : dfaShardWords suffix541 6 = bucket541 := by decide +kernel
theorem close541 (v : List Int) (hv : v ∈ dfaShardWords suffix541 6) : ClosedSkeleton12 v := by
  rw [cov541] at hv
  simp only [bucket541,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k541_0
  · exact hv.symm ▸ k541_1
  · exact hv.symm ▸ k541_2
  · exact hv.symm ▸ k541_3
  · exact hv.symm ▸ k541_4
  · exact hv.symm ▸ k541_5
  · exact hv.symm ▸ k541_6
  · exact hv.symm ▸ k541_7
  · exact hv.symm ▸ k541_8
  · exact hv.symm ▸ k541_9
  · exact hv.symm ▸ k541_10
  · exact hv.symm ▸ k541_11
  · exact hv.symm ▸ k541_12
  · exact hv.symm ▸ k541_13
  · exact hv.symm ▸ k541_14
  · exact hv.symm ▸ k541_15
  · exact hv.symm ▸ k541_16
  · exact hv.symm ▸ k541_17
  · exact hv.symm ▸ k541_18
#print axioms close541
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix542 : List Int := [6,-1,-1,6,-1,-6]
private def w542_0 : List Int := [6,-1,-6,1,-6,-1,6,-1,-1,6,-1,-6]
private theorem k542_0 : ClosedSkeleton12 w542_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_1 : List Int := [6,-1,6,1,-6,-1,6,-1,-1,6,-1,-6]
private theorem k542_1 : ClosedSkeleton12 w542_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_2 : List Int := [-1,-6,-1,-1,6,-1,6,-1,-1,6,-1,-6]
private theorem k542_2 : ClosedSkeleton12 w542_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_3 : List Int := [6,1,6,-1,-6,1,6,-1,-1,6,-1,-6]
private theorem k542_3 : ClosedSkeleton12 w542_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_4 : List Int := [1,-6,-1,-1,6,1,6,-1,-1,6,-1,-6]
private theorem k542_4 : ClosedSkeleton12 w542_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_5 : List Int := [1,-6,1,1,6,1,6,-1,-1,6,-1,-6]
private theorem k542_5 : ClosedSkeleton12 w542_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w542_6 : List Int := [-6,-1,-1,-1,-1,6,6,-1,-1,6,-1,-6]
private theorem k542_6 : ClosedSkeleton12 w542_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket542 : List (List Int) := [w542_0,w542_1,w542_2,w542_3,w542_4,w542_5,w542_6]
private theorem cov542 : dfaShardWords suffix542 6 = bucket542 := by decide +kernel
theorem close542 (v : List Int) (hv : v ∈ dfaShardWords suffix542 6) : ClosedSkeleton12 v := by
  rw [cov542] at hv
  simp only [bucket542,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k542_0
  · exact hv.symm ▸ k542_1
  · exact hv.symm ▸ k542_2
  · exact hv.symm ▸ k542_3
  · exact hv.symm ▸ k542_4
  · exact hv.symm ▸ k542_5
  · exact hv.symm ▸ k542_6
#print axioms close542
end AK3.Cost13.Batch
