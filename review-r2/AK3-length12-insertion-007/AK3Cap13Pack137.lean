import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix551 : List Int := [6,1,1,6,-1,-6]
private def w551_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,1,6,-1,-6]
private theorem k551_0 : ClosedSkeleton12 w551_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_1 : List Int := [-1,-6,1,1,-6,-1,6,1,1,6,-1,-6]
private theorem k551_1 : ClosedSkeleton12 w551_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_2 : List Int := [-6,1,6,-1,6,-1,6,1,1,6,-1,-6]
private theorem k551_2 : ClosedSkeleton12 w551_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w551_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w551_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_2 28 (by decide +kernel))
private def w551_3 : List Int := [-6,1,6,1,6,-1,6,1,1,6,-1,-6]
private theorem k551_3 : ClosedSkeleton12 w551_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w551_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w551_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w551_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_3 28 (by decide +kernel))
private def w551_4 : List Int := [6,6,1,6,6,-1,6,1,1,6,-1,-6]
private theorem k551_4 : ClosedSkeleton12 w551_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_5 : List Int := [-6,-1,-1,-6,1,1,6,1,1,6,-1,-6]
private theorem k551_5 : ClosedSkeleton12 w551_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_6 : List Int := [6,-1,-6,-1,-6,1,6,1,1,6,-1,-6]
private theorem k551_6 : ClosedSkeleton12 w551_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_7 : List Int := [6,-1,6,-1,-6,1,6,1,1,6,-1,-6]
private theorem k551_7 : ClosedSkeleton12 w551_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_8 : List Int := [1,6,-1,-1,6,1,6,1,1,6,-1,-6]
private theorem k551_8 : ClosedSkeleton12 w551_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_9 : List Int := [-6,-6,1,6,6,1,6,1,1,6,-1,-6]
private theorem k551_9 : ClosedSkeleton12 w551_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_10 : List Int := [1,-6,-1,-6,-1,6,6,1,1,6,-1,-6]
private theorem k551_10 : ClosedSkeleton12 w551_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w551_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 28 (by decide +kernel))
private def w551_11 : List Int := [1,-6,1,-6,-1,6,6,1,1,6,-1,-6]
private theorem k551_11 : ClosedSkeleton12 w551_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_12 : List Int := [-1,-1,6,1,1,6,6,1,1,6,-1,-6]
private theorem k551_12 : ClosedSkeleton12 w551_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_13 : List Int := [6,1,-6,-6,1,6,6,1,1,6,-1,-6]
private theorem k551_13 : ClosedSkeleton12 w551_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_14 : List Int := [-1,-6,-6,-1,6,6,6,1,1,6,-1,-6]
private theorem k551_14 : ClosedSkeleton12 w551_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket551 : List (List Int) := [w551_0,w551_1,w551_2,w551_3,w551_4,w551_5,w551_6,w551_7,w551_8,w551_9,w551_10,w551_11,w551_12,w551_13,w551_14]
private theorem cov551 : dfaShardWords suffix551 6 = bucket551 := by decide +kernel
theorem close551 (v : List Int) (hv : v ∈ dfaShardWords suffix551 6) : ClosedSkeleton12 v := by
  rw [cov551] at hv
  simp only [bucket551,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k551_0
  · exact hv.symm ▸ k551_1
  · exact hv.symm ▸ k551_2
  · exact hv.symm ▸ k551_3
  · exact hv.symm ▸ k551_4
  · exact hv.symm ▸ k551_5
  · exact hv.symm ▸ k551_6
  · exact hv.symm ▸ k551_7
  · exact hv.symm ▸ k551_8
  · exact hv.symm ▸ k551_9
  · exact hv.symm ▸ k551_10
  · exact hv.symm ▸ k551_11
  · exact hv.symm ▸ k551_12
  · exact hv.symm ▸ k551_13
  · exact hv.symm ▸ k551_14
#print axioms close551
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix552 : List Int := [-1,-6,1,6,-1,-6]
private def w552_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,1,6,-1,-6]
private theorem k552_0 : ClosedSkeleton12 w552_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w552_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_0 28 (by decide +kernel))
private def w552_1 : List Int := [-6,1,6,6,6,-1,-1,-6,1,6,-1,-6]
private theorem k552_1 : ClosedSkeleton12 w552_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_2 : List Int := [-6,1,1,6,1,-6,-1,-6,1,6,-1,-6]
private theorem k552_2 : ClosedSkeleton12 w552_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w552_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_2 28 (by decide +kernel))
private def w552_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,1,6,-1,-6]
private theorem k552_3 : ClosedSkeleton12 w552_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,1,6,-1,-6]
private theorem k552_4 : ClosedSkeleton12 w552_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,1,6,-1,-6]
private theorem k552_5 : ClosedSkeleton12 w552_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_6 : List Int := [-6,-6,1,1,1,6,-1,-6,1,6,-1,-6]
private theorem k552_6 : ClosedSkeleton12 w552_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_7 : List Int := [6,1,1,-6,1,6,-1,-6,1,6,-1,-6]
private theorem k552_7 : ClosedSkeleton12 w552_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_8 : List Int := [6,1,1,6,1,6,-1,-6,1,6,-1,-6]
private theorem k552_8 : ClosedSkeleton12 w552_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_8 28 (by decide +kernel))
private def w552_9 : List Int := [-6,-1,6,1,6,6,-1,-6,1,6,-1,-6]
private theorem k552_9 : ClosedSkeleton12 w552_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket552 : List (List Int) := [w552_0,w552_1,w552_2,w552_3,w552_4,w552_5,w552_6,w552_7,w552_8,w552_9]
private theorem cov552 : dfaShardWords suffix552 6 = bucket552 := by decide +kernel
theorem close552 (v : List Int) (hv : v ∈ dfaShardWords suffix552 6) : ClosedSkeleton12 v := by
  rw [cov552] at hv
  simp only [bucket552,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k552_0
  · exact hv.symm ▸ k552_1
  · exact hv.symm ▸ k552_2
  · exact hv.symm ▸ k552_3
  · exact hv.symm ▸ k552_4
  · exact hv.symm ▸ k552_5
  · exact hv.symm ▸ k552_6
  · exact hv.symm ▸ k552_7
  · exact hv.symm ▸ k552_8
  · exact hv.symm ▸ k552_9
#print axioms close552
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix553 : List Int := [1,-6,1,6,-1,-6]
private def w553_0 : List Int := [6,-1,-1,-1,6,1,1,-6,1,6,-1,-6]
private theorem k553_0 : ClosedSkeleton12 w553_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_1 : List Int := [6,1,1,1,6,1,1,-6,1,6,-1,-6]
private theorem k553_1 : ClosedSkeleton12 w553_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,1,6,-1,-6]
private theorem k553_2 : ClosedSkeleton12 w553_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,1,6,-1,-6]
private theorem k553_3 : ClosedSkeleton12 w553_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,1,6,-1,-6]
private theorem k553_4 : ClosedSkeleton12 w553_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_5 : List Int := [6,6,1,-6,-6,-6,1,-6,1,6,-1,-6]
private theorem k553_5 : ClosedSkeleton12 w553_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,1,6,-1,-6]
private theorem k553_6 : ClosedSkeleton12 w553_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w553_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w553_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w553_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w553_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w553_6 28 (by decide +kernel))
private def w553_7 : List Int := [-6,1,6,-1,6,6,1,-6,1,6,-1,-6]
private theorem k553_7 : ClosedSkeleton12 w553_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_8 : List Int := [-6,1,6,1,6,6,1,-6,1,6,-1,-6]
private theorem k553_8 : ClosedSkeleton12 w553_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_9 : List Int := [6,6,1,6,6,6,1,-6,1,6,-1,-6]
private theorem k553_9 : ClosedSkeleton12 w553_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket553 : List (List Int) := [w553_0,w553_1,w553_2,w553_3,w553_4,w553_5,w553_6,w553_7,w553_8,w553_9]
private theorem cov553 : dfaShardWords suffix553 6 = bucket553 := by decide +kernel
theorem close553 (v : List Int) (hv : v ∈ dfaShardWords suffix553 6) : ClosedSkeleton12 v := by
  rw [cov553] at hv
  simp only [bucket553,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k553_0
  · exact hv.symm ▸ k553_1
  · exact hv.symm ▸ k553_2
  · exact hv.symm ▸ k553_3
  · exact hv.symm ▸ k553_4
  · exact hv.symm ▸ k553_5
  · exact hv.symm ▸ k553_6
  · exact hv.symm ▸ k553_7
  · exact hv.symm ▸ k553_8
  · exact hv.symm ▸ k553_9
#print axioms close553
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix554 : List Int := [-6,-6,1,6,-1,-6]
private def w554_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,1,6,-1,-6]
private theorem k554_0 : ClosedSkeleton12 w554_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w554_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w554_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w554_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w554_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w554_0 28 (by decide +kernel))
private def w554_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,1,6,-1,-6]
private theorem k554_1 : ClosedSkeleton12 w554_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_2 : List Int := [-1,6,6,1,6,-1,-6,-6,1,6,-1,-6]
private theorem k554_2 : ClosedSkeleton12 w554_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_3 : List Int := [-1,-6,1,6,1,1,-6,-6,1,6,-1,-6]
private theorem k554_3 : ClosedSkeleton12 w554_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,1,6,-1,-6]
private theorem k554_4 : ClosedSkeleton12 w554_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_5 : List Int := [1,6,6,-1,6,1,-6,-6,1,6,-1,-6]
private theorem k554_5 : ClosedSkeleton12 w554_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_6 : List Int := [1,6,6,1,6,1,-6,-6,1,6,-1,-6]
private theorem k554_6 : ClosedSkeleton12 w554_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_7 : List Int := [-1,-1,6,6,6,1,-6,-6,1,6,-1,-6]
private theorem k554_7 : ClosedSkeleton12 w554_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,1,6,-1,-6]
private theorem k554_8 : ClosedSkeleton12 w554_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_9 : List Int := [-1,6,1,1,1,-6,-6,-6,1,6,-1,-6]
private theorem k554_9 : ClosedSkeleton12 w554_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket554 : List (List Int) := [w554_0,w554_1,w554_2,w554_3,w554_4,w554_5,w554_6,w554_7,w554_8,w554_9]
private theorem cov554 : dfaShardWords suffix554 6 = bucket554 := by decide +kernel
theorem close554 (v : List Int) (hv : v ∈ dfaShardWords suffix554 6) : ClosedSkeleton12 v := by
  rw [cov554] at hv
  simp only [bucket554,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k554_0
  · exact hv.symm ▸ k554_1
  · exact hv.symm ▸ k554_2
  · exact hv.symm ▸ k554_3
  · exact hv.symm ▸ k554_4
  · exact hv.symm ▸ k554_5
  · exact hv.symm ▸ k554_6
  · exact hv.symm ▸ k554_7
  · exact hv.symm ▸ k554_8
  · exact hv.symm ▸ k554_9
#print axioms close554
end AK3.Cost13.Batch
