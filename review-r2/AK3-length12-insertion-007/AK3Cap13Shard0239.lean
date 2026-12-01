import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix239 : List Int := [6,1,6,6,6,-1]
private def w239_0 : List Int := [6,6,-1,-1,-1,-1,6,1,6,6,6,-1]
private theorem k239_0 : ClosedSkeleton12 w239_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_1 : List Int := [-1,6,6,-1,-1,-1,6,1,6,6,6,-1]
private theorem k239_1 : ClosedSkeleton12 w239_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_2 : List Int := [-6,-1,6,1,-6,-1,6,1,6,6,6,-1]
private theorem k239_2 : ClosedSkeleton12 w239_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_3 : List Int := [6,-1,-6,1,6,-1,6,1,6,6,6,-1]
private theorem k239_3 : ClosedSkeleton12 w239_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_4 : List Int := [6,-1,6,1,6,-1,6,1,6,6,6,-1]
private theorem k239_4 : ClosedSkeleton12 w239_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_5 : List Int := [-1,-1,-1,6,6,-1,6,1,6,6,6,-1]
private theorem k239_5 : ClosedSkeleton12 w239_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_6 : List Int := [1,1,1,6,6,-1,6,1,6,6,6,-1]
private theorem k239_6 : ClosedSkeleton12 w239_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_6 28 (by decide +kernel))
private def w239_7 : List Int := [-1,6,6,1,1,1,6,1,6,6,6,-1]
private theorem k239_7 : ClosedSkeleton12 w239_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_8 : List Int := [-6,-6,-6,-6,1,1,6,1,6,6,6,-1]
private theorem k239_8 : ClosedSkeleton12 w239_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_8 28 (by decide +kernel))
private def w239_9 : List Int := [-6,1,6,-1,-6,1,6,1,6,6,6,-1]
private theorem k239_9 : ClosedSkeleton12 w239_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_10 : List Int := [-6,1,6,1,-6,1,6,1,6,6,6,-1]
private theorem k239_10 : ClosedSkeleton12 w239_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_11 : List Int := [6,1,-6,-1,6,1,6,1,6,6,6,-1]
private theorem k239_11 : ClosedSkeleton12 w239_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 28 (by decide +kernel))
private def w239_12 : List Int := [-1,6,1,-6,-1,6,6,1,6,6,6,-1]
private theorem k239_12 : ClosedSkeleton12 w239_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_13 : List Int := [-1,6,1,6,-1,6,6,1,6,6,6,-1]
private theorem k239_13 : ClosedSkeleton12 w239_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_13 28 (by decide +kernel))
private def w239_14 : List Int := [1,6,-1,-6,1,6,6,1,6,6,6,-1]
private theorem k239_14 : ClosedSkeleton12 w239_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_14 28 (by decide +kernel))
private def w239_15 : List Int := [-1,-1,-1,-1,6,6,6,1,6,6,6,-1]
private theorem k239_15 : ClosedSkeleton12 w239_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_16 : List Int := [-6,1,1,6,6,6,6,1,6,6,6,-1]
private theorem k239_16 : ClosedSkeleton12 w239_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket239 : List (List Int) := [w239_0,w239_1,w239_2,w239_3,w239_4,w239_5,w239_6,w239_7,w239_8,w239_9,w239_10,w239_11,w239_12,w239_13,w239_14,w239_15,w239_16]
private theorem cov239 : dfaShardWords suffix239 6 = bucket239 := by decide +kernel
theorem close239 (v : List Int) (hv : v ∈ dfaShardWords suffix239 6) : ClosedSkeleton12 v := by
  rw [cov239] at hv
  simp only [bucket239,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k239_0
  · exact hv.symm ▸ k239_1
  · exact hv.symm ▸ k239_2
  · exact hv.symm ▸ k239_3
  · exact hv.symm ▸ k239_4
  · exact hv.symm ▸ k239_5
  · exact hv.symm ▸ k239_6
  · exact hv.symm ▸ k239_7
  · exact hv.symm ▸ k239_8
  · exact hv.symm ▸ k239_9
  · exact hv.symm ▸ k239_10
  · exact hv.symm ▸ k239_11
  · exact hv.symm ▸ k239_12
  · exact hv.symm ▸ k239_13
  · exact hv.symm ▸ k239_14
  · exact hv.symm ▸ k239_15
  · exact hv.symm ▸ k239_16
#print axioms close239
end AK3.Cost13.Batch
