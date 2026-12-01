import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix409 : List Int := [1,-6,-1,-1,6,1]
private def w409_0 : List Int := [1,-6,-6,-6,1,1,1,-6,-1,-1,6,1]
private theorem k409_0 : ClosedSkeleton12 w409_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_1 : List Int := [1,6,6,6,1,1,1,-6,-1,-1,6,1]
private theorem k409_1 : ClosedSkeleton12 w409_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_2 : List Int := [-6,-6,-1,-1,-1,-6,1,-6,-1,-1,6,1]
private theorem k409_2 : ClosedSkeleton12 w409_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w409_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_2 28 (by decide +kernel))
private def w409_3 : List Int := [-6,-6,1,1,1,-6,1,-6,-1,-1,6,1]
private theorem k409_3 : ClosedSkeleton12 w409_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_3 28 (by decide +kernel))
private def w409_4 : List Int := [6,1,1,-6,1,-6,1,-6,-1,-1,6,1]
private theorem k409_4 : ClosedSkeleton12 w409_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_5 : List Int := [6,1,1,6,1,-6,1,-6,-1,-1,6,1]
private theorem k409_5 : ClosedSkeleton12 w409_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_6 : List Int := [-1,-6,-1,-1,-6,-6,1,-6,-1,-1,6,1]
private theorem k409_6 : ClosedSkeleton12 w409_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w409_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_6 28 (by decide +kernel))
private def w409_7 : List Int := [-1,-1,-1,-6,-6,-6,1,-6,-1,-1,6,1]
private theorem k409_7 : ClosedSkeleton12 w409_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_8 : List Int := [1,1,1,-6,-6,-6,1,-6,-1,-1,6,1]
private theorem k409_8 : ClosedSkeleton12 w409_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_8 28 (by decide +kernel))
private def w409_9 : List Int := [6,6,-1,-1,-1,6,1,-6,-1,-1,6,1]
private theorem k409_9 : ClosedSkeleton12 w409_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w409_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w409_9 28 (by decide +kernel))
private def w409_10 : List Int := [-1,6,6,-1,-1,6,1,-6,-1,-1,6,1]
private theorem k409_10 : ClosedSkeleton12 w409_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_11 : List Int := [6,6,1,1,1,6,1,-6,-1,-1,6,1]
private theorem k409_11 : ClosedSkeleton12 w409_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_12 : List Int := [1,1,6,6,1,6,1,-6,-1,-1,6,1]
private theorem k409_12 : ClosedSkeleton12 w409_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_13 : List Int := [6,-1,-6,1,6,6,1,-6,-1,-1,6,1]
private theorem k409_13 : ClosedSkeleton12 w409_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_14 : List Int := [6,-1,6,1,6,6,1,-6,-1,-1,6,1]
private theorem k409_14 : ClosedSkeleton12 w409_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_15 : List Int := [-1,-1,-1,6,6,6,1,-6,-1,-1,6,1]
private theorem k409_15 : ClosedSkeleton12 w409_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w409_16 : List Int := [1,1,1,6,6,6,1,-6,-1,-1,6,1]
private theorem k409_16 : ClosedSkeleton12 w409_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket409 : List (List Int) := [w409_0,w409_1,w409_2,w409_3,w409_4,w409_5,w409_6,w409_7,w409_8,w409_9,w409_10,w409_11,w409_12,w409_13,w409_14,w409_15,w409_16]
private theorem cov409 : dfaShardWords suffix409 6 = bucket409 := by decide +kernel
theorem close409 (v : List Int) (hv : v ∈ dfaShardWords suffix409 6) : ClosedSkeleton12 v := by
  rw [cov409] at hv
  simp only [bucket409,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k409_0
  · exact hv.symm ▸ k409_1
  · exact hv.symm ▸ k409_2
  · exact hv.symm ▸ k409_3
  · exact hv.symm ▸ k409_4
  · exact hv.symm ▸ k409_5
  · exact hv.symm ▸ k409_6
  · exact hv.symm ▸ k409_7
  · exact hv.symm ▸ k409_8
  · exact hv.symm ▸ k409_9
  · exact hv.symm ▸ k409_10
  · exact hv.symm ▸ k409_11
  · exact hv.symm ▸ k409_12
  · exact hv.symm ▸ k409_13
  · exact hv.symm ▸ k409_14
  · exact hv.symm ▸ k409_15
  · exact hv.symm ▸ k409_16
#print axioms close409
end AK3.Cost13.Batch
