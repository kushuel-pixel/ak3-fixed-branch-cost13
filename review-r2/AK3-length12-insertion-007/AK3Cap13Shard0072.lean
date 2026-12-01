import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix72 : List Int := [-1,-1,6,6,-1,-1]
private def w72_0 : List Int := [1,6,-1,-1,-1,-1,-1,-1,6,6,-1,-1]
private theorem k72_0 : ClosedSkeleton12 w72_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_1 : List Int := [-6,-6,1,6,-1,-1,-1,-1,6,6,-1,-1]
private theorem k72_1 : ClosedSkeleton12 w72_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,-1,6,6,-1,-1]
private theorem k72_2 : ClosedSkeleton12 w72_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_3 : List Int := [-1,-1,-6,1,-6,-1,-1,-1,6,6,-1,-1]
private theorem k72_3 : ClosedSkeleton12 w72_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_4 : List Int := [-6,-6,-6,1,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_4 : ClosedSkeleton12 w72_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_5 : List Int := [6,6,6,1,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_5 : ClosedSkeleton12 w72_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_6 : List Int := [1,-6,-1,6,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_6 : ClosedSkeleton12 w72_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_6 28 (by decide +kernel))
private def w72_7 : List Int := [1,-6,1,6,6,-1,-1,-1,6,6,-1,-1]
private theorem k72_7 : ClosedSkeleton12 w72_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,-1,6,6,-1,-1]
private theorem k72_8 : ClosedSkeleton12 w72_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w72_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_8 28 (by decide +kernel))
private def w72_9 : List Int := [6,-1,-1,-6,1,-6,-1,-1,6,6,-1,-1]
private theorem k72_9 : ClosedSkeleton12 w72_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,-1,6,6,-1,-1]
private theorem k72_10 : ClosedSkeleton12 w72_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_11 : List Int := [-1,6,1,1,-6,-6,-1,-1,6,6,-1,-1]
private theorem k72_11 : ClosedSkeleton12 w72_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_12 : List Int := [-6,1,1,-6,-1,6,-1,-1,6,6,-1,-1]
private theorem k72_12 : ClosedSkeleton12 w72_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_13 : List Int := [1,1,-6,-6,-1,6,-1,-1,6,6,-1,-1]
private theorem k72_13 : ClosedSkeleton12 w72_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w72_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_13 28 (by decide +kernel))
private def w72_14 : List Int := [-1,-6,-6,1,1,6,-1,-1,6,6,-1,-1]
private theorem k72_14 : ClosedSkeleton12 w72_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w72_15 : List Int := [-6,1,-6,-1,6,6,-1,-1,6,6,-1,-1]
private theorem k72_15 : ClosedSkeleton12 w72_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w72_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w72_15 28 (by decide +kernel))
private def w72_16 : List Int := [6,1,-6,1,6,6,-1,-1,6,6,-1,-1]
private theorem k72_16 : ClosedSkeleton12 w72_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket72 : List (List Int) := [w72_0,w72_1,w72_2,w72_3,w72_4,w72_5,w72_6,w72_7,w72_8,w72_9,w72_10,w72_11,w72_12,w72_13,w72_14,w72_15,w72_16]
private theorem cov72 : dfaShardWords suffix72 6 = bucket72 := by decide +kernel
theorem close72 (v : List Int) (hv : v ∈ dfaShardWords suffix72 6) : ClosedSkeleton12 v := by
  rw [cov72] at hv
  simp only [bucket72,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k72_0
  · exact hv.symm ▸ k72_1
  · exact hv.symm ▸ k72_2
  · exact hv.symm ▸ k72_3
  · exact hv.symm ▸ k72_4
  · exact hv.symm ▸ k72_5
  · exact hv.symm ▸ k72_6
  · exact hv.symm ▸ k72_7
  · exact hv.symm ▸ k72_8
  · exact hv.symm ▸ k72_9
  · exact hv.symm ▸ k72_10
  · exact hv.symm ▸ k72_11
  · exact hv.symm ▸ k72_12
  · exact hv.symm ▸ k72_13
  · exact hv.symm ▸ k72_14
  · exact hv.symm ▸ k72_15
  · exact hv.symm ▸ k72_16
#print axioms close72
end AK3.Cost13.Batch
