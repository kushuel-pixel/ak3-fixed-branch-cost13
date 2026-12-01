import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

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
