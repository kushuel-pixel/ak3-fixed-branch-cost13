import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix128 : List Int := [6,-1,6,1,-6,-1]
private def w128_0 : List Int := [-1,-6,-6,-6,-1,-1,6,-1,6,1,-6,-1]
private theorem k128_0 : ClosedSkeleton12 w128_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_0 28 (by decide +kernel))
private def w128_1 : List Int := [6,6,-1,6,-1,-1,6,-1,6,1,-6,-1]
private theorem k128_1 : ClosedSkeleton12 w128_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_2 : List Int := [-1,6,6,6,-1,-1,6,-1,6,1,-6,-1]
private theorem k128_2 : ClosedSkeleton12 w128_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_2 28 (by decide +kernel))
private def w128_3 : List Int := [1,-6,-1,-6,-6,-1,6,-1,6,1,-6,-1]
private theorem k128_3 : ClosedSkeleton12 w128_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_4 : List Int := [1,-6,1,-6,-6,-1,6,-1,6,1,-6,-1]
private theorem k128_4 : ClosedSkeleton12 w128_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_5 : List Int := [-1,-1,-6,-1,6,-1,6,-1,6,1,-6,-1]
private theorem k128_5 : ClosedSkeleton12 w128_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_6 : List Int := [-1,-1,-6,1,6,-1,6,-1,6,1,-6,-1]
private theorem k128_6 : ClosedSkeleton12 w128_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_7 : List Int := [1,-6,-6,-6,1,1,6,-1,6,1,-6,-1]
private theorem k128_7 : ClosedSkeleton12 w128_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_7 28 (by decide +kernel))
private def w128_8 : List Int := [1,6,6,6,1,1,6,-1,6,1,-6,-1]
private theorem k128_8 : ClosedSkeleton12 w128_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_9 : List Int := [6,6,-1,-1,-1,6,6,-1,6,1,-6,-1]
private theorem k128_9 : ClosedSkeleton12 w128_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_10 : List Int := [-1,6,6,-1,-1,6,6,-1,6,1,-6,-1]
private theorem k128_10 : ClosedSkeleton12 w128_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w128_10 28 (by decide +kernel))
private def w128_11 : List Int := [6,6,1,1,1,6,6,-1,6,1,-6,-1]
private theorem k128_11 : ClosedSkeleton12 w128_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_12 : List Int := [1,1,6,6,1,6,6,-1,6,1,-6,-1]
private theorem k128_12 : ClosedSkeleton12 w128_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_13 : List Int := [6,-1,-6,1,6,6,6,-1,6,1,-6,-1]
private theorem k128_13 : ClosedSkeleton12 w128_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_14 : List Int := [6,-1,6,1,6,6,6,-1,6,1,-6,-1]
private theorem k128_14 : ClosedSkeleton12 w128_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w128_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w128_14 28 (by decide +kernel))
private def w128_15 : List Int := [-1,-1,-1,6,6,6,6,-1,6,1,-6,-1]
private theorem k128_15 : ClosedSkeleton12 w128_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w128_16 : List Int := [1,1,1,6,6,6,6,-1,6,1,-6,-1]
private theorem k128_16 : ClosedSkeleton12 w128_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket128 : List (List Int) := [w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8,w128_9,w128_10,w128_11,w128_12,w128_13,w128_14,w128_15,w128_16]
private theorem cov128 : dfaShardWords suffix128 6 = bucket128 := by decide +kernel
theorem close128 (v : List Int) (hv : v ∈ dfaShardWords suffix128 6) : ClosedSkeleton12 v := by
  rw [cov128] at hv
  simp only [bucket128,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k128_0
  · exact hv.symm ▸ k128_1
  · exact hv.symm ▸ k128_2
  · exact hv.symm ▸ k128_3
  · exact hv.symm ▸ k128_4
  · exact hv.symm ▸ k128_5
  · exact hv.symm ▸ k128_6
  · exact hv.symm ▸ k128_7
  · exact hv.symm ▸ k128_8
  · exact hv.symm ▸ k128_9
  · exact hv.symm ▸ k128_10
  · exact hv.symm ▸ k128_11
  · exact hv.symm ▸ k128_12
  · exact hv.symm ▸ k128_13
  · exact hv.symm ▸ k128_14
  · exact hv.symm ▸ k128_15
  · exact hv.symm ▸ k128_16
#print axioms close128
end AK3.Cost13.Batch
