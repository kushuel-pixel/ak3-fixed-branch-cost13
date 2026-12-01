import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix848 : List Int := [6,1,1,-6,1,6]
private def w848_0 : List Int := [-6,-6,-6,-6,-1,-1,6,1,1,-6,1,6]
private theorem k848_0 : ClosedSkeleton12 w848_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_1 : List Int := [-1,-6,-6,-6,-6,-1,6,1,1,-6,1,6]
private theorem k848_1 : ClosedSkeleton12 w848_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_2 : List Int := [6,6,1,1,1,1,6,1,1,-6,1,6]
private theorem k848_2 : ClosedSkeleton12 w848_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 28 (by decide +kernel))
private def w848_3 : List Int := [1,1,6,6,1,1,6,1,1,-6,1,6]
private theorem k848_3 : ClosedSkeleton12 w848_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w848_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 28 (by decide +kernel))
private def w848_4 : List Int := [-6,-1,6,1,-6,1,6,1,1,-6,1,6]
private theorem k848_4 : ClosedSkeleton12 w848_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_5 : List Int := [6,-1,-6,1,6,1,6,1,1,-6,1,6]
private theorem k848_5 : ClosedSkeleton12 w848_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_6 : List Int := [6,-1,6,1,6,1,6,1,1,-6,1,6]
private theorem k848_6 : ClosedSkeleton12 w848_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_7 : List Int := [-1,-1,-1,6,6,1,6,1,1,-6,1,6]
private theorem k848_7 : ClosedSkeleton12 w848_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_8 : List Int := [1,1,1,6,6,1,6,1,1,-6,1,6]
private theorem k848_8 : ClosedSkeleton12 w848_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w848_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_8 28 (by decide +kernel))
private def w848_9 : List Int := [1,6,1,6,-1,6,6,1,1,-6,1,6]
private theorem k848_9 : ClosedSkeleton12 w848_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w848_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_9 28 (by decide +kernel))
private def w848_10 : List Int := [6,1,6,6,-1,6,6,1,1,-6,1,6]
private theorem k848_10 : ClosedSkeleton12 w848_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_11 : List Int := [-1,6,-1,-6,1,6,6,1,1,-6,1,6]
private theorem k848_11 : ClosedSkeleton12 w848_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_11 28 (by decide +kernel))
private def w848_12 : List Int := [1,6,-1,6,1,6,6,1,1,-6,1,6]
private theorem k848_12 : ClosedSkeleton12 w848_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_13 : List Int := [-6,-1,-1,6,6,6,6,1,1,-6,1,6]
private theorem k848_13 : ClosedSkeleton12 w848_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket848 : List (List Int) := [w848_0,w848_1,w848_2,w848_3,w848_4,w848_5,w848_6,w848_7,w848_8,w848_9,w848_10,w848_11,w848_12,w848_13]
private theorem cov848 : dfaShardWords suffix848 6 = bucket848 := by decide +kernel
theorem close848 (v : List Int) (hv : v ∈ dfaShardWords suffix848 6) : ClosedSkeleton12 v := by
  rw [cov848] at hv
  simp only [bucket848,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k848_0
  · exact hv.symm ▸ k848_1
  · exact hv.symm ▸ k848_2
  · exact hv.symm ▸ k848_3
  · exact hv.symm ▸ k848_4
  · exact hv.symm ▸ k848_5
  · exact hv.symm ▸ k848_6
  · exact hv.symm ▸ k848_7
  · exact hv.symm ▸ k848_8
  · exact hv.symm ▸ k848_9
  · exact hv.symm ▸ k848_10
  · exact hv.symm ▸ k848_11
  · exact hv.symm ▸ k848_12
  · exact hv.symm ▸ k848_13
#print axioms close848
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix849 : List Int := [-1,-6,1,-6,1,6]
private def w849_0 : List Int := [6,1,-6,-1,-1,-1,-1,-6,1,-6,1,6]
private theorem k849_0 : ClosedSkeleton12 w849_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_0 28 (by decide +kernel))
private def w849_1 : List Int := [6,6,1,-6,-1,-1,-1,-6,1,-6,1,6]
private theorem k849_1 : ClosedSkeleton12 w849_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w849_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_1 28 (by decide +kernel))
private def w849_2 : List Int := [1,1,6,-1,-6,-1,-1,-6,1,-6,1,6]
private theorem k849_2 : ClosedSkeleton12 w849_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_3 : List Int := [1,6,-1,-6,-6,-1,-1,-6,1,-6,1,6]
private theorem k849_3 : ClosedSkeleton12 w849_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_3 28 (by decide +kernel))
private def w849_4 : List Int := [-1,-1,6,-1,6,-1,-1,-6,1,-6,1,6]
private theorem k849_4 : ClosedSkeleton12 w849_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_5 : List Int := [-1,6,-1,6,6,-1,-1,-6,1,-6,1,6]
private theorem k849_5 : ClosedSkeleton12 w849_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_6 : List Int := [6,1,1,-6,-1,-6,-1,-6,1,-6,1,6]
private theorem k849_6 : ClosedSkeleton12 w849_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w849_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_6 28 (by decide +kernel))
private def w849_7 : List Int := [6,1,1,6,-1,-6,-1,-6,1,-6,1,6]
private theorem k849_7 : ClosedSkeleton12 w849_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w849_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 28 (by decide +kernel))
private def w849_8 : List Int := [6,6,6,6,1,-6,-1,-6,1,-6,1,6]
private theorem k849_8 : ClosedSkeleton12 w849_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_9 : List Int := [1,6,-1,-1,-6,-6,-1,-6,1,-6,1,6]
private theorem k849_9 : ClosedSkeleton12 w849_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_10 : List Int := [1,-6,-6,-1,-1,6,-1,-6,1,-6,1,6]
private theorem k849_10 : ClosedSkeleton12 w849_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_11 : List Int := [-1,-1,-6,-6,1,6,-1,-6,1,-6,1,6]
private theorem k849_11 : ClosedSkeleton12 w849_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_12 : List Int := [6,-1,-6,-1,6,6,-1,-6,1,-6,1,6]
private theorem k849_12 : ClosedSkeleton12 w849_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_13 : List Int := [6,-1,6,-1,6,6,-1,-6,1,-6,1,6]
private theorem k849_13 : ClosedSkeleton12 w849_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket849 : List (List Int) := [w849_0,w849_1,w849_2,w849_3,w849_4,w849_5,w849_6,w849_7,w849_8,w849_9,w849_10,w849_11,w849_12,w849_13]
private theorem cov849 : dfaShardWords suffix849 6 = bucket849 := by decide +kernel
theorem close849 (v : List Int) (hv : v ∈ dfaShardWords suffix849 6) : ClosedSkeleton12 v := by
  rw [cov849] at hv
  simp only [bucket849,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k849_0
  · exact hv.symm ▸ k849_1
  · exact hv.symm ▸ k849_2
  · exact hv.symm ▸ k849_3
  · exact hv.symm ▸ k849_4
  · exact hv.symm ▸ k849_5
  · exact hv.symm ▸ k849_6
  · exact hv.symm ▸ k849_7
  · exact hv.symm ▸ k849_8
  · exact hv.symm ▸ k849_9
  · exact hv.symm ▸ k849_10
  · exact hv.symm ▸ k849_11
  · exact hv.symm ▸ k849_12
  · exact hv.symm ▸ k849_13
#print axioms close849
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix850 : List Int := [1,-6,1,-6,1,6]
private def w850_0 : List Int := [6,6,1,-6,1,1,1,-6,1,-6,1,6]
private theorem k850_0 : ClosedSkeleton12 w850_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_1 : List Int := [1,6,1,-6,-6,1,1,-6,1,-6,1,6]
private theorem k850_1 : ClosedSkeleton12 w850_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_2 : List Int := [-1,-1,6,1,6,1,1,-6,1,-6,1,6]
private theorem k850_2 : ClosedSkeleton12 w850_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_3 : List Int := [-6,1,1,-6,-1,-6,1,-6,1,-6,1,6]
private theorem k850_3 : ClosedSkeleton12 w850_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_4 : List Int := [1,1,-6,-6,-1,-6,1,-6,1,-6,1,6]
private theorem k850_4 : ClosedSkeleton12 w850_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_4 28 (by decide +kernel))
private def w850_5 : List Int := [-1,-6,-6,1,1,-6,1,-6,1,-6,1,6]
private theorem k850_5 : ClosedSkeleton12 w850_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_5 28 (by decide +kernel))
private def w850_6 : List Int := [1,6,1,1,-6,-6,1,-6,1,-6,1,6]
private theorem k850_6 : ClosedSkeleton12 w850_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 28 (by decide +kernel))
private def w850_7 : List Int := [6,1,6,1,-6,-6,1,-6,1,-6,1,6]
private theorem k850_7 : ClosedSkeleton12 w850_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_8 : List Int := [-1,-1,-6,-6,-1,6,1,-6,1,-6,1,6]
private theorem k850_8 : ClosedSkeleton12 w850_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_9 : List Int := [1,-6,-6,1,1,6,1,-6,1,-6,1,6]
private theorem k850_9 : ClosedSkeleton12 w850_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_10 : List Int := [6,-1,-1,6,1,6,1,-6,1,-6,1,6]
private theorem k850_10 : ClosedSkeleton12 w850_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_11 : List Int := [-6,-1,-6,-1,6,6,1,-6,1,-6,1,6]
private theorem k850_11 : ClosedSkeleton12 w850_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_12 : List Int := [-1,6,1,1,6,6,1,-6,1,-6,1,6]
private theorem k850_12 : ClosedSkeleton12 w850_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_12 28 (by decide +kernel))
def bucket850 : List (List Int) := [w850_0,w850_1,w850_2,w850_3,w850_4,w850_5,w850_6,w850_7,w850_8,w850_9,w850_10,w850_11,w850_12]
private theorem cov850 : dfaShardWords suffix850 6 = bucket850 := by decide +kernel
theorem close850 (v : List Int) (hv : v ∈ dfaShardWords suffix850 6) : ClosedSkeleton12 v := by
  rw [cov850] at hv
  simp only [bucket850,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k850_0
  · exact hv.symm ▸ k850_1
  · exact hv.symm ▸ k850_2
  · exact hv.symm ▸ k850_3
  · exact hv.symm ▸ k850_4
  · exact hv.symm ▸ k850_5
  · exact hv.symm ▸ k850_6
  · exact hv.symm ▸ k850_7
  · exact hv.symm ▸ k850_8
  · exact hv.symm ▸ k850_9
  · exact hv.symm ▸ k850_10
  · exact hv.symm ▸ k850_11
  · exact hv.symm ▸ k850_12
#print axioms close850
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix851 : List Int := [-6,-6,1,-6,1,6]
private def w851_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-6,1,-6,1,6]
private theorem k851_0 : ClosedSkeleton12 w851_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-6,1,-6,1,6]
private theorem k851_1 : ClosedSkeleton12 w851_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_2 : List Int := [6,6,6,6,6,1,-6,-6,1,-6,1,6]
private theorem k851_2 : ClosedSkeleton12 w851_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_3 : List Int := [-6,1,6,-1,-1,-6,-6,-6,1,-6,1,6]
private theorem k851_3 : ClosedSkeleton12 w851_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w851_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 28 (by decide +kernel))
private def w851_4 : List Int := [6,6,1,6,-1,-6,-6,-6,1,-6,1,6]
private theorem k851_4 : ClosedSkeleton12 w851_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_5 : List Int := [-6,1,6,1,1,-6,-6,-6,1,-6,1,6]
private theorem k851_5 : ClosedSkeleton12 w851_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_6 : List Int := [6,6,1,6,1,-6,-6,-6,1,-6,1,6]
private theorem k851_6 : ClosedSkeleton12 w851_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-6,1,-6,1,6]
private theorem k851_7 : ClosedSkeleton12 w851_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket851 : List (List Int) := [w851_0,w851_1,w851_2,w851_3,w851_4,w851_5,w851_6,w851_7]
private theorem cov851 : dfaShardWords suffix851 6 = bucket851 := by decide +kernel
theorem close851 (v : List Int) (hv : v ∈ dfaShardWords suffix851 6) : ClosedSkeleton12 v := by
  rw [cov851] at hv
  simp only [bucket851,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k851_0
  · exact hv.symm ▸ k851_1
  · exact hv.symm ▸ k851_2
  · exact hv.symm ▸ k851_3
  · exact hv.symm ▸ k851_4
  · exact hv.symm ▸ k851_5
  · exact hv.symm ▸ k851_6
  · exact hv.symm ▸ k851_7
#print axioms close851
end AK3.Cost13.Batch
