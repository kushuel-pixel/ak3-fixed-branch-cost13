import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix27 : List Int := [-1,-1,-1,-6,-1,-1]
private def w27_0 : List Int := [1,-6,-6,-1,-1,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_0 : ClosedSkeleton12 w27_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_0 28 (by decide +kernel))
private def w27_1 : List Int := [-6,1,-6,1,-6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_1 : ClosedSkeleton12 w27_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_2 : List Int := [-6,-6,1,-6,-6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_2 : ClosedSkeleton12 w27_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_3 : List Int := [6,-1,-6,-1,6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_3 : ClosedSkeleton12 w27_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_4 : List Int := [6,-1,6,-1,6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_4 : ClosedSkeleton12 w27_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,-1,-1,-6,-1,-1]
private theorem k27_5 : ClosedSkeleton12 w27_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_6 : List Int := [-1,-1,-6,1,1,-6,-1,-1,-1,-6,-1,-1]
private theorem k27_6 : ClosedSkeleton12 w27_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_7 : List Int := [1,1,1,1,-6,-6,-1,-1,-1,-6,-1,-1]
private theorem k27_7 : ClosedSkeleton12 w27_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_8 : List Int := [-6,-6,-6,-1,-1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_8 : ClosedSkeleton12 w27_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_9 : List Int := [6,6,6,-1,-1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_9 : ClosedSkeleton12 w27_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_10 : List Int := [-6,-1,-6,-6,-1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_10 : ClosedSkeleton12 w27_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_11 : List Int := [-1,-6,1,6,1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_11 : ClosedSkeleton12 w27_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w27_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_11 28 (by decide +kernel))
private def w27_12 : List Int := [1,6,6,-1,6,6,-1,-1,-1,-6,-1,-1]
private theorem k27_12 : ClosedSkeleton12 w27_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_13 : List Int := [1,6,6,1,6,6,-1,-1,-1,-6,-1,-1]
private theorem k27_13 : ClosedSkeleton12 w27_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_14 : List Int := [-1,-1,6,6,6,6,-1,-1,-1,-6,-1,-1]
private theorem k27_14 : ClosedSkeleton12 w27_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w27_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_14 28 (by decide +kernel))
def bucket27 : List (List Int) := [w27_0,w27_1,w27_2,w27_3,w27_4,w27_5,w27_6,w27_7,w27_8,w27_9,w27_10,w27_11,w27_12,w27_13,w27_14]
private theorem cov27 : dfaShardWords suffix27 6 = bucket27 := by decide +kernel
theorem close27 (v : List Int) (hv : v ∈ dfaShardWords suffix27 6) : ClosedSkeleton12 v := by
  rw [cov27] at hv
  simp only [bucket27,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k27_0
  · exact hv.symm ▸ k27_1
  · exact hv.symm ▸ k27_2
  · exact hv.symm ▸ k27_3
  · exact hv.symm ▸ k27_4
  · exact hv.symm ▸ k27_5
  · exact hv.symm ▸ k27_6
  · exact hv.symm ▸ k27_7
  · exact hv.symm ▸ k27_8
  · exact hv.symm ▸ k27_9
  · exact hv.symm ▸ k27_10
  · exact hv.symm ▸ k27_11
  · exact hv.symm ▸ k27_12
  · exact hv.symm ▸ k27_13
  · exact hv.symm ▸ k27_14
#print axioms close27
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix28 : List Int := [-6,-1,-1,-6,-1,-1]
private def w28_0 : List Int := [-6,-6,1,-6,-1,-1,-6,-1,-1,-6,-1,-1]
private theorem k28_0 : ClosedSkeleton12 w28_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_1 : List Int := [1,1,-6,-1,-6,-1,-6,-1,-1,-6,-1,-1]
private theorem k28_1 : ClosedSkeleton12 w28_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_2 : List Int := [-1,-6,-1,6,6,-1,-6,-1,-1,-6,-1,-1]
private theorem k28_2 : ClosedSkeleton12 w28_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_3 : List Int := [6,6,1,-6,1,1,-6,-1,-1,-6,-1,-1]
private theorem k28_3 : ClosedSkeleton12 w28_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_4 : List Int := [1,6,1,-6,-6,1,-6,-1,-1,-6,-1,-1]
private theorem k28_4 : ClosedSkeleton12 w28_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_5 : List Int := [-1,-1,6,1,6,1,-6,-1,-1,-6,-1,-1]
private theorem k28_5 : ClosedSkeleton12 w28_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_6 : List Int := [-6,1,1,-6,-1,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_6 : ClosedSkeleton12 w28_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w28_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w28_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w28_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w28_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w28_6 28 (by decide +kernel))
private def w28_7 : List Int := [1,1,-6,-6,-1,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_7 : ClosedSkeleton12 w28_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_8 : List Int := [-1,-6,-6,1,1,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_8 : ClosedSkeleton12 w28_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_9 : List Int := [1,6,1,1,-6,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_9 : ClosedSkeleton12 w28_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_10 : List Int := [6,1,6,1,-6,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_10 : ClosedSkeleton12 w28_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket28 : List (List Int) := [w28_0,w28_1,w28_2,w28_3,w28_4,w28_5,w28_6,w28_7,w28_8,w28_9,w28_10]
private theorem cov28 : dfaShardWords suffix28 6 = bucket28 := by decide +kernel
theorem close28 (v : List Int) (hv : v ∈ dfaShardWords suffix28 6) : ClosedSkeleton12 v := by
  rw [cov28] at hv
  simp only [bucket28,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k28_0
  · exact hv.symm ▸ k28_1
  · exact hv.symm ▸ k28_2
  · exact hv.symm ▸ k28_3
  · exact hv.symm ▸ k28_4
  · exact hv.symm ▸ k28_5
  · exact hv.symm ▸ k28_6
  · exact hv.symm ▸ k28_7
  · exact hv.symm ▸ k28_8
  · exact hv.symm ▸ k28_9
  · exact hv.symm ▸ k28_10
#print axioms close28
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix29 : List Int := [6,-1,-1,-6,-1,-1]
private def w29_0 : List Int := [-1,6,-1,-1,-1,-1,6,-1,-1,-6,-1,-1]
private theorem k29_0 : ClosedSkeleton12 w29_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_1 : List Int := [-6,-6,-6,-1,6,-1,6,-1,-1,-6,-1,-1]
private theorem k29_1 : ClosedSkeleton12 w29_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_2 : List Int := [6,6,6,-1,6,-1,6,-1,-1,-6,-1,-1]
private theorem k29_2 : ClosedSkeleton12 w29_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_3 : List Int := [6,6,-1,-6,1,1,6,-1,-1,-6,-1,-1]
private theorem k29_3 : ClosedSkeleton12 w29_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w29_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_3 28 (by decide +kernel))
private def w29_4 : List Int := [1,1,6,1,-6,1,6,-1,-1,-6,-1,-1]
private theorem k29_4 : ClosedSkeleton12 w29_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_5 : List Int := [-1,6,1,-6,-6,1,6,-1,-1,-6,-1,-1]
private theorem k29_5 : ClosedSkeleton12 w29_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w29_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_5 28 (by decide +kernel))
private def w29_6 : List Int := [1,1,6,1,6,1,6,-1,-1,-6,-1,-1]
private theorem k29_6 : ClosedSkeleton12 w29_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w29_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 28 (by decide +kernel))
private def w29_7 : List Int := [-1,6,1,6,6,1,6,-1,-1,-6,-1,-1]
private theorem k29_7 : ClosedSkeleton12 w29_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_7 28 (by decide +kernel))
private def w29_8 : List Int := [-6,-1,-1,-6,-1,6,6,-1,-1,-6,-1,-1]
private theorem k29_8 : ClosedSkeleton12 w29_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_9 : List Int := [6,-1,-1,-6,1,6,6,-1,-1,-6,-1,-1]
private theorem k29_9 : ClosedSkeleton12 w29_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_10 : List Int := [1,6,1,1,6,6,6,-1,-1,-6,-1,-1]
private theorem k29_10 : ClosedSkeleton12 w29_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_11 : List Int := [6,1,6,1,6,6,6,-1,-1,-6,-1,-1]
private theorem k29_11 : ClosedSkeleton12 w29_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket29 : List (List Int) := [w29_0,w29_1,w29_2,w29_3,w29_4,w29_5,w29_6,w29_7,w29_8,w29_9,w29_10,w29_11]
private theorem cov29 : dfaShardWords suffix29 6 = bucket29 := by decide +kernel
theorem close29 (v : List Int) (hv : v ∈ dfaShardWords suffix29 6) : ClosedSkeleton12 v := by
  rw [cov29] at hv
  simp only [bucket29,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k29_0
  · exact hv.symm ▸ k29_1
  · exact hv.symm ▸ k29_2
  · exact hv.symm ▸ k29_3
  · exact hv.symm ▸ k29_4
  · exact hv.symm ▸ k29_5
  · exact hv.symm ▸ k29_6
  · exact hv.symm ▸ k29_7
  · exact hv.symm ▸ k29_8
  · exact hv.symm ▸ k29_9
  · exact hv.symm ▸ k29_10
  · exact hv.symm ▸ k29_11
#print axioms close29
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix30 : List Int := [-1,-6,-1,-6,-1,-1]
private def w30_0 : List Int := [1,6,1,6,-1,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_0 : ClosedSkeleton12 w30_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_1 : List Int := [6,1,6,6,-1,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_1 : ClosedSkeleton12 w30_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_2 : List Int := [6,6,-1,-1,-6,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_2 : ClosedSkeleton12 w30_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w30_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 28 (by decide +kernel))
private def w30_3 : List Int := [-1,6,6,-1,-6,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_3 : ClosedSkeleton12 w30_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w30_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w30_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w30_3 28 (by decide +kernel))
private def w30_4 : List Int := [-6,-1,-1,6,6,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_4 : ClosedSkeleton12 w30_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_5 : List Int := [6,6,-1,-6,-1,-6,-1,-6,-1,-6,-1,-1]
private theorem k30_5 : ClosedSkeleton12 w30_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_6 : List Int := [-6,-1,-6,1,1,-6,-1,-6,-1,-6,-1,-1]
private theorem k30_6 : ClosedSkeleton12 w30_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-6,-1,-6,-1,-1]
private theorem k30_7 : ClosedSkeleton12 w30_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_8 : List Int := [6,1,6,-1,-1,6,-1,-6,-1,-6,-1,-1]
private theorem k30_8 : ClosedSkeleton12 w30_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w30_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w30_8 28 (by decide +kernel))
private def w30_9 : List Int := [-6,-6,1,6,1,6,-1,-6,-1,-6,-1,-1]
private theorem k30_9 : ClosedSkeleton12 w30_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_10 : List Int := [1,1,6,-1,6,6,-1,-6,-1,-6,-1,-1]
private theorem k30_10 : ClosedSkeleton12 w30_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket30 : List (List Int) := [w30_0,w30_1,w30_2,w30_3,w30_4,w30_5,w30_6,w30_7,w30_8,w30_9,w30_10]
private theorem cov30 : dfaShardWords suffix30 6 = bucket30 := by decide +kernel
theorem close30 (v : List Int) (hv : v ∈ dfaShardWords suffix30 6) : ClosedSkeleton12 v := by
  rw [cov30] at hv
  simp only [bucket30,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k30_0
  · exact hv.symm ▸ k30_1
  · exact hv.symm ▸ k30_2
  · exact hv.symm ▸ k30_3
  · exact hv.symm ▸ k30_4
  · exact hv.symm ▸ k30_5
  · exact hv.symm ▸ k30_6
  · exact hv.symm ▸ k30_7
  · exact hv.symm ▸ k30_8
  · exact hv.symm ▸ k30_9
  · exact hv.symm ▸ k30_10
#print axioms close30
end AK3.Cost13.Batch
