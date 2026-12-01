import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix13 : List Int := [-6,1,-6,-1,-1,-1]
private def w13_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,-6,-1,-1,-1]
private theorem k13_0 : ClosedSkeleton12 w13_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_0 28 (by decide +kernel))
private def w13_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_1 : ClosedSkeleton12 w13_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_1 28 (by decide +kernel))
private def w13_2 : List Int := [1,-6,1,1,-6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_2 : ClosedSkeleton12 w13_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_3 : ClosedSkeleton12 w13_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_3 28 (by decide +kernel))
private def w13_4 : List Int := [1,6,6,6,6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_4 : ClosedSkeleton12 w13_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_4 28 (by decide +kernel))
private def w13_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,-6,-1,-1,-1]
private theorem k13_5 : ClosedSkeleton12 w13_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_6 : List Int := [-6,1,-6,1,-6,1,-6,1,-6,-1,-1,-1]
private theorem k13_6 : ClosedSkeleton12 w13_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_6 28 (by decide +kernel))
private def w13_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,-6,-1,-1,-1]
private theorem k13_7 : ClosedSkeleton12 w13_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 28 (by decide +kernel))
private def w13_8 : List Int := [6,-1,-6,-1,6,1,-6,1,-6,-1,-1,-1]
private theorem k13_8 : ClosedSkeleton12 w13_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_9 : List Int := [6,-1,6,-1,6,1,-6,1,-6,-1,-1,-1]
private theorem k13_9 : ClosedSkeleton12 w13_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_10 : ClosedSkeleton12 w13_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_11 : List Int := [-6,1,6,6,-1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_11 : ClosedSkeleton12 w13_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_12 : List Int := [1,6,1,6,1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_12 : ClosedSkeleton12 w13_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_13 : List Int := [6,1,6,6,1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_13 : ClosedSkeleton12 w13_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,-6,-1,-1,-1]
private theorem k13_14 : ClosedSkeleton12 w13_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket13 : List (List Int) := [w13_0,w13_1,w13_2,w13_3,w13_4,w13_5,w13_6,w13_7,w13_8,w13_9,w13_10,w13_11,w13_12,w13_13,w13_14]
private theorem cov13 : dfaShardWords suffix13 6 = bucket13 := by decide +kernel
theorem close13 (v : List Int) (hv : v ∈ dfaShardWords suffix13 6) : ClosedSkeleton12 v := by
  rw [cov13] at hv
  simp only [bucket13,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k13_0
  · exact hv.symm ▸ k13_1
  · exact hv.symm ▸ k13_2
  · exact hv.symm ▸ k13_3
  · exact hv.symm ▸ k13_4
  · exact hv.symm ▸ k13_5
  · exact hv.symm ▸ k13_6
  · exact hv.symm ▸ k13_7
  · exact hv.symm ▸ k13_8
  · exact hv.symm ▸ k13_9
  · exact hv.symm ▸ k13_10
  · exact hv.symm ▸ k13_11
  · exact hv.symm ▸ k13_12
  · exact hv.symm ▸ k13_13
  · exact hv.symm ▸ k13_14
#print axioms close13
end AK3.Cost13.Batch
