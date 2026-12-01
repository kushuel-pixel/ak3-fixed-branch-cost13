import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix396 : List Int := [-1,-1,-6,-6,-6,1]
private def w396_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-1,-6,-6,-6,1]
private theorem k396_0 : ClosedSkeleton12 w396_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_1 : List Int := [6,6,6,-1,-1,-1,-1,-1,-6,-6,-6,1]
private theorem k396_1 : ClosedSkeleton12 w396_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-1,-6,-6,-6,1]
private theorem k396_2 : ClosedSkeleton12 w396_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_2 28 (by decide +kernel))
private def w396_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_3 : ClosedSkeleton12 w396_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_4 : List Int := [1,6,6,-1,6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_4 : ClosedSkeleton12 w396_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_5 : List Int := [1,6,6,1,6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_5 : ClosedSkeleton12 w396_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_6 : List Int := [-1,-1,6,6,6,-1,-1,-1,-6,-6,-6,1]
private theorem k396_6 : ClosedSkeleton12 w396_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_7 : ClosedSkeleton12 w396_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w396_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_7 28 (by decide +kernel))
private def w396_8 : List Int := [6,-1,6,-1,-1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_8 : ClosedSkeleton12 w396_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_9 : ClosedSkeleton12 w396_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_10 : List Int := [-6,-6,-1,6,1,-6,-1,-1,-6,-6,-6,1]
private theorem k396_10 : ClosedSkeleton12 w396_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-1,-6,-6,-6,1]
private theorem k396_11 : ClosedSkeleton12 w396_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_12 : List Int := [-6,1,1,1,-6,-6,-1,-1,-6,-6,-6,1]
private theorem k396_12 : ClosedSkeleton12 w396_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w396_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_12 28 (by decide +kernel))
private def w396_13 : List Int := [1,1,-6,1,-6,-6,-1,-1,-6,-6,-6,1]
private theorem k396_13 : ClosedSkeleton12 w396_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_13 28 (by decide +kernel))
private def w396_14 : List Int := [6,-1,-1,-1,6,6,-1,-1,-6,-6,-6,1]
private theorem k396_14 : ClosedSkeleton12 w396_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w396_15 : List Int := [6,1,1,1,6,6,-1,-1,-6,-6,-6,1]
private theorem k396_15 : ClosedSkeleton12 w396_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w396_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w396_15 28 (by decide +kernel))
def bucket396 : List (List Int) := [w396_0,w396_1,w396_2,w396_3,w396_4,w396_5,w396_6,w396_7,w396_8,w396_9,w396_10,w396_11,w396_12,w396_13,w396_14,w396_15]
private theorem cov396 : dfaShardWords suffix396 6 = bucket396 := by decide +kernel
theorem close396 (v : List Int) (hv : v ∈ dfaShardWords suffix396 6) : ClosedSkeleton12 v := by
  rw [cov396] at hv
  simp only [bucket396,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k396_0
  · exact hv.symm ▸ k396_1
  · exact hv.symm ▸ k396_2
  · exact hv.symm ▸ k396_3
  · exact hv.symm ▸ k396_4
  · exact hv.symm ▸ k396_5
  · exact hv.symm ▸ k396_6
  · exact hv.symm ▸ k396_7
  · exact hv.symm ▸ k396_8
  · exact hv.symm ▸ k396_9
  · exact hv.symm ▸ k396_10
  · exact hv.symm ▸ k396_11
  · exact hv.symm ▸ k396_12
  · exact hv.symm ▸ k396_13
  · exact hv.symm ▸ k396_14
  · exact hv.symm ▸ k396_15
#print axioms close396
end AK3.Cost13.Batch
