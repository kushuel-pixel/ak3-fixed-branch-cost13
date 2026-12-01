import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix163 : List Int := [-6,-1,-1,-1,6,-1]
private def w163_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-1,-1,-1,6,-1]
private theorem k163_0 : ClosedSkeleton12 w163_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_0 28 (by decide +kernel))
private def w163_1 : List Int := [-6,1,1,6,-1,-1,-6,-1,-1,-1,6,-1]
private theorem k163_1 : ClosedSkeleton12 w163_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_2 : List Int := [6,1,6,-1,-6,-1,-6,-1,-1,-1,6,-1]
private theorem k163_2 : ClosedSkeleton12 w163_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_3 : List Int := [1,-6,-1,-1,6,-1,-6,-1,-1,-1,6,-1]
private theorem k163_3 : ClosedSkeleton12 w163_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_4 : List Int := [1,-6,1,1,6,-1,-6,-1,-1,-1,6,-1]
private theorem k163_4 : ClosedSkeleton12 w163_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_4 28 (by decide +kernel))
private def w163_5 : List Int := [1,1,1,1,1,1,-6,-1,-1,-1,6,-1]
private theorem k163_5 : ClosedSkeleton12 w163_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_5 28 (by decide +kernel))
private def w163_6 : List Int := [6,6,-1,-6,-6,1,-6,-1,-1,-1,6,-1]
private theorem k163_6 : ClosedSkeleton12 w163_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_7 : List Int := [1,6,1,-6,-1,-6,-6,-1,-1,-1,6,-1]
private theorem k163_7 : ClosedSkeleton12 w163_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_8 : List Int := [6,-1,-6,-6,1,-6,-6,-1,-1,-1,6,-1]
private theorem k163_8 : ClosedSkeleton12 w163_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_9 : List Int := [6,-1,6,6,1,-6,-6,-1,-1,-1,6,-1]
private theorem k163_9 : ClosedSkeleton12 w163_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w163_10 : List Int := [-1,6,6,1,-6,-6,-6,-1,-1,-1,6,-1]
private theorem k163_10 : ClosedSkeleton12 w163_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w163_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w163_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w163_10 28 (by decide +kernel))
private def w163_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-1,-1,-1,6,-1]
private theorem k163_11 : ClosedSkeleton12 w163_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket163 : List (List Int) := [w163_0,w163_1,w163_2,w163_3,w163_4,w163_5,w163_6,w163_7,w163_8,w163_9,w163_10,w163_11]
private theorem cov163 : dfaShardWords suffix163 6 = bucket163 := by decide +kernel
theorem close163 (v : List Int) (hv : v ∈ dfaShardWords suffix163 6) : ClosedSkeleton12 v := by
  rw [cov163] at hv
  simp only [bucket163,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k163_0
  · exact hv.symm ▸ k163_1
  · exact hv.symm ▸ k163_2
  · exact hv.symm ▸ k163_3
  · exact hv.symm ▸ k163_4
  · exact hv.symm ▸ k163_5
  · exact hv.symm ▸ k163_6
  · exact hv.symm ▸ k163_7
  · exact hv.symm ▸ k163_8
  · exact hv.symm ▸ k163_9
  · exact hv.symm ▸ k163_10
  · exact hv.symm ▸ k163_11
#print axioms close163
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix164 : List Int := [6,-1,-1,-1,6,-1]
private def w164_0 : List Int := [6,1,1,-6,-1,-1,6,-1,-1,-1,6,-1]
private theorem k164_0 : ClosedSkeleton12 w164_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_1 : List Int := [6,1,1,6,-1,-1,6,-1,-1,-1,6,-1]
private theorem k164_1 : ClosedSkeleton12 w164_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_1 28 (by decide +kernel))
private def w164_2 : List Int := [1,6,-1,-1,-6,-1,6,-1,-1,-1,6,-1]
private theorem k164_2 : ClosedSkeleton12 w164_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 28 (by decide +kernel))
private def w164_3 : List Int := [-6,1,-6,1,6,-1,6,-1,-1,-1,6,-1]
private theorem k164_3 : ClosedSkeleton12 w164_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_4 : List Int := [-6,-6,-1,-6,-6,1,6,-1,-1,-1,6,-1]
private theorem k164_4 : ClosedSkeleton12 w164_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w164_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_4 28 (by decide +kernel))
private def w164_5 : List Int := [-6,-6,-1,6,6,1,6,-1,-1,-1,6,-1]
private theorem k164_5 : ClosedSkeleton12 w164_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_6 : List Int := [1,-6,-1,6,-1,6,6,-1,-1,-1,6,-1]
private theorem k164_6 : ClosedSkeleton12 w164_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_7 : List Int := [1,-6,1,6,-1,6,6,-1,-1,-1,6,-1]
private theorem k164_7 : ClosedSkeleton12 w164_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_7 28 (by decide +kernel))
private def w164_8 : List Int := [-6,-1,-6,-6,1,6,6,-1,-1,-1,6,-1]
private theorem k164_8 : ClosedSkeleton12 w164_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_9 : List Int := [-1,6,6,1,6,6,6,-1,-1,-1,6,-1]
private theorem k164_9 : ClosedSkeleton12 w164_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket164 : List (List Int) := [w164_0,w164_1,w164_2,w164_3,w164_4,w164_5,w164_6,w164_7,w164_8,w164_9]
private theorem cov164 : dfaShardWords suffix164 6 = bucket164 := by decide +kernel
theorem close164 (v : List Int) (hv : v ∈ dfaShardWords suffix164 6) : ClosedSkeleton12 v := by
  rw [cov164] at hv
  simp only [bucket164,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k164_0
  · exact hv.symm ▸ k164_1
  · exact hv.symm ▸ k164_2
  · exact hv.symm ▸ k164_3
  · exact hv.symm ▸ k164_4
  · exact hv.symm ▸ k164_5
  · exact hv.symm ▸ k164_6
  · exact hv.symm ▸ k164_7
  · exact hv.symm ▸ k164_8
  · exact hv.symm ▸ k164_9
#print axioms close164
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix165 : List Int := [-1,-6,-1,-1,6,-1]
private def w165_0 : List Int := [-1,-6,-6,-6,-1,-1,-1,-6,-1,-1,6,-1]
private theorem k165_0 : ClosedSkeleton12 w165_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_1 : List Int := [6,6,-1,6,-1,-1,-1,-6,-1,-1,6,-1]
private theorem k165_1 : ClosedSkeleton12 w165_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_2 : List Int := [-1,6,6,6,-1,-1,-1,-6,-1,-1,6,-1]
private theorem k165_2 : ClosedSkeleton12 w165_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_3 : List Int := [1,-6,-1,-6,-6,-1,-1,-6,-1,-1,6,-1]
private theorem k165_3 : ClosedSkeleton12 w165_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_4 : List Int := [1,-6,1,-6,-6,-1,-1,-6,-1,-1,6,-1]
private theorem k165_4 : ClosedSkeleton12 w165_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_5 : List Int := [-1,-1,-6,-1,6,-1,-1,-6,-1,-1,6,-1]
private theorem k165_5 : ClosedSkeleton12 w165_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_6 : List Int := [-1,-1,-6,1,6,-1,-1,-6,-1,-1,6,-1]
private theorem k165_6 : ClosedSkeleton12 w165_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_7 : List Int := [-6,-6,-1,-1,-1,-6,-1,-6,-1,-1,6,-1]
private theorem k165_7 : ClosedSkeleton12 w165_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_8 : List Int := [-6,-6,1,1,1,-6,-1,-6,-1,-1,6,-1]
private theorem k165_8 : ClosedSkeleton12 w165_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_9 : List Int := [6,1,1,-6,1,-6,-1,-6,-1,-1,6,-1]
private theorem k165_9 : ClosedSkeleton12 w165_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_10 : List Int := [6,1,1,6,1,-6,-1,-6,-1,-1,6,-1]
private theorem k165_10 : ClosedSkeleton12 w165_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_11 : List Int := [-1,-6,-1,-1,-6,-6,-1,-6,-1,-1,6,-1]
private theorem k165_11 : ClosedSkeleton12 w165_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_12 : List Int := [-1,-1,-1,-6,-6,-6,-1,-6,-1,-1,6,-1]
private theorem k165_12 : ClosedSkeleton12 w165_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w165_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_12 28 (by decide +kernel))
private def w165_13 : List Int := [1,1,1,-6,-6,-6,-1,-6,-1,-1,6,-1]
private theorem k165_13 : ClosedSkeleton12 w165_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_14 : List Int := [6,6,-1,-1,-1,6,-1,-6,-1,-1,6,-1]
private theorem k165_14 : ClosedSkeleton12 w165_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_14 28 (by decide +kernel))
private def w165_15 : List Int := [-1,6,6,-1,-1,6,-1,-6,-1,-1,6,-1]
private theorem k165_15 : ClosedSkeleton12 w165_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_15 28 (by decide +kernel))
private def w165_16 : List Int := [6,6,1,1,1,6,-1,-6,-1,-1,6,-1]
private theorem k165_16 : ClosedSkeleton12 w165_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_17 : List Int := [1,1,6,6,1,6,-1,-6,-1,-1,6,-1]
private theorem k165_17 : ClosedSkeleton12 w165_17 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w165_17 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_17 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_17 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_17 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_17 28 (by decide +kernel))
private def w165_18 : List Int := [6,-1,-6,1,6,6,-1,-6,-1,-1,6,-1]
private theorem k165_18 : ClosedSkeleton12 w165_18 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_18 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_18 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_18 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_18 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_18 28 (by decide +kernel))
private def w165_19 : List Int := [6,-1,6,1,6,6,-1,-6,-1,-1,6,-1]
private theorem k165_19 : ClosedSkeleton12 w165_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w165_20 : List Int := [-1,-1,-1,6,6,6,-1,-6,-1,-1,6,-1]
private theorem k165_20 : ClosedSkeleton12 w165_20 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_20 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w165_20 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_20 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_20 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w165_20 28 (by decide +kernel))
private def w165_21 : List Int := [1,1,1,6,6,6,-1,-6,-1,-1,6,-1]
private theorem k165_21 : ClosedSkeleton12 w165_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket165 : List (List Int) := [w165_0,w165_1,w165_2,w165_3,w165_4,w165_5,w165_6,w165_7,w165_8,w165_9,w165_10,w165_11,w165_12,w165_13,w165_14,w165_15,w165_16,w165_17,w165_18,w165_19,w165_20,w165_21]
private theorem cov165 : dfaShardWords suffix165 6 = bucket165 := by decide +kernel
theorem close165 (v : List Int) (hv : v ∈ dfaShardWords suffix165 6) : ClosedSkeleton12 v := by
  rw [cov165] at hv
  simp only [bucket165,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k165_0
  · exact hv.symm ▸ k165_1
  · exact hv.symm ▸ k165_2
  · exact hv.symm ▸ k165_3
  · exact hv.symm ▸ k165_4
  · exact hv.symm ▸ k165_5
  · exact hv.symm ▸ k165_6
  · exact hv.symm ▸ k165_7
  · exact hv.symm ▸ k165_8
  · exact hv.symm ▸ k165_9
  · exact hv.symm ▸ k165_10
  · exact hv.symm ▸ k165_11
  · exact hv.symm ▸ k165_12
  · exact hv.symm ▸ k165_13
  · exact hv.symm ▸ k165_14
  · exact hv.symm ▸ k165_15
  · exact hv.symm ▸ k165_16
  · exact hv.symm ▸ k165_17
  · exact hv.symm ▸ k165_18
  · exact hv.symm ▸ k165_19
  · exact hv.symm ▸ k165_20
  · exact hv.symm ▸ k165_21
#print axioms close165
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix166 : List Int := [1,-6,-1,-1,6,-1]
private def w166_0 : List Int := [-1,-6,-6,-6,1,1,1,-6,-1,-1,6,-1]
private theorem k166_0 : ClosedSkeleton12 w166_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_1 : List Int := [6,6,-1,6,1,1,1,-6,-1,-1,6,-1]
private theorem k166_1 : ClosedSkeleton12 w166_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_2 : List Int := [-1,6,6,6,1,1,1,-6,-1,-1,6,-1]
private theorem k166_2 : ClosedSkeleton12 w166_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_2 28 (by decide +kernel))
private def w166_3 : List Int := [6,-1,-1,-1,-6,1,1,-6,-1,-1,6,-1]
private theorem k166_3 : ClosedSkeleton12 w166_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_3 28 (by decide +kernel))
private def w166_4 : List Int := [6,1,1,1,-6,1,1,-6,-1,-1,6,-1]
private theorem k166_4 : ClosedSkeleton12 w166_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_5 : List Int := [-1,-6,1,-6,-6,1,1,-6,-1,-1,6,-1]
private theorem k166_5 : ClosedSkeleton12 w166_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_6 : List Int := [-6,-1,-1,-1,6,1,1,-6,-1,-1,6,-1]
private theorem k166_6 : ClosedSkeleton12 w166_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_7 : List Int := [-6,1,1,1,6,1,1,-6,-1,-1,6,-1]
private theorem k166_7 : ClosedSkeleton12 w166_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_8 : List Int := [1,1,-6,1,6,1,1,-6,-1,-1,6,-1]
private theorem k166_8 : ClosedSkeleton12 w166_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_9 : List Int := [6,-1,-1,6,-1,-6,1,-6,-1,-1,6,-1]
private theorem k166_9 : ClosedSkeleton12 w166_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_9 28 (by decide +kernel))
private def w166_10 : List Int := [1,-6,-1,-1,-6,-6,1,-6,-1,-1,6,-1]
private theorem k166_10 : ClosedSkeleton12 w166_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_11 : List Int := [1,-6,1,1,-6,-6,1,-6,-1,-1,6,-1]
private theorem k166_11 : ClosedSkeleton12 w166_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_12 : List Int := [1,6,6,-1,-1,6,1,-6,-1,-1,6,-1]
private theorem k166_12 : ClosedSkeleton12 w166_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_13 : List Int := [-1,-1,6,6,-1,6,1,-6,-1,-1,6,-1]
private theorem k166_13 : ClosedSkeleton12 w166_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_14 : List Int := [1,6,6,1,1,6,1,-6,-1,-1,6,-1]
private theorem k166_14 : ClosedSkeleton12 w166_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_15 : List Int := [-1,-1,6,6,1,6,1,-6,-1,-1,6,-1]
private theorem k166_15 : ClosedSkeleton12 w166_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_16 : List Int := [6,1,6,-1,6,6,1,-6,-1,-1,6,-1]
private theorem k166_16 : ClosedSkeleton12 w166_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_16 28 (by decide +kernel))
def bucket166 : List (List Int) := [w166_0,w166_1,w166_2,w166_3,w166_4,w166_5,w166_6,w166_7,w166_8,w166_9,w166_10,w166_11,w166_12,w166_13,w166_14,w166_15,w166_16]
private theorem cov166 : dfaShardWords suffix166 6 = bucket166 := by decide +kernel
theorem close166 (v : List Int) (hv : v ∈ dfaShardWords suffix166 6) : ClosedSkeleton12 v := by
  rw [cov166] at hv
  simp only [bucket166,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k166_0
  · exact hv.symm ▸ k166_1
  · exact hv.symm ▸ k166_2
  · exact hv.symm ▸ k166_3
  · exact hv.symm ▸ k166_4
  · exact hv.symm ▸ k166_5
  · exact hv.symm ▸ k166_6
  · exact hv.symm ▸ k166_7
  · exact hv.symm ▸ k166_8
  · exact hv.symm ▸ k166_9
  · exact hv.symm ▸ k166_10
  · exact hv.symm ▸ k166_11
  · exact hv.symm ▸ k166_12
  · exact hv.symm ▸ k166_13
  · exact hv.symm ▸ k166_14
  · exact hv.symm ▸ k166_15
  · exact hv.symm ▸ k166_16
#print axioms close166
end AK3.Cost13.Batch
