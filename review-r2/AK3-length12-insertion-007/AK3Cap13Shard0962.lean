import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix962 : List Int := [6,6,1,6,6,6]
private def w962_0 : List Int := [1,-6,-6,-1,-1,-1,6,6,1,6,6,6]
private theorem k962_0 : ClosedSkeleton12 w962_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w962_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_0 28 (by decide +kernel))
private def w962_1 : List Int := [-6,1,-6,1,-6,-1,6,6,1,6,6,6]
private theorem k962_1 : ClosedSkeleton12 w962_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_2 : List Int := [-6,-6,1,-6,-6,-1,6,6,1,6,6,6]
private theorem k962_2 : ClosedSkeleton12 w962_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w962_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_2 28 (by decide +kernel))
private def w962_3 : List Int := [6,-1,-6,-1,6,-1,6,6,1,6,6,6]
private theorem k962_3 : ClosedSkeleton12 w962_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_4 : List Int := [6,-1,6,-1,6,-1,6,6,1,6,6,6]
private theorem k962_4 : ClosedSkeleton12 w962_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_5 : List Int := [1,-6,-6,1,1,1,6,6,1,6,6,6]
private theorem k962_5 : ClosedSkeleton12 w962_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_6 : List Int := [6,-1,-1,6,1,1,6,6,1,6,6,6]
private theorem k962_6 : ClosedSkeleton12 w962_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_7 : List Int := [-6,1,-6,-1,-6,1,6,6,1,6,6,6]
private theorem k962_7 : ClosedSkeleton12 w962_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_8 : List Int := [6,1,-6,1,-6,1,6,6,1,6,6,6]
private theorem k962_8 : ClosedSkeleton12 w962_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_9 : List Int := [-6,-1,-6,-1,6,1,6,6,1,6,6,6]
private theorem k962_9 : ClosedSkeleton12 w962_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_10 : List Int := [-1,6,1,1,6,1,6,6,1,6,6,6]
private theorem k962_10 : ClosedSkeleton12 w962_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_11 : List Int := [-6,-6,-6,-1,-1,6,6,6,1,6,6,6]
private theorem k962_11 : ClosedSkeleton12 w962_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w962_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w962_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w962_11 28 (by decide +kernel))
private def w962_12 : List Int := [6,6,6,-1,-1,6,6,6,1,6,6,6]
private theorem k962_12 : ClosedSkeleton12 w962_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_13 : List Int := [-6,-1,-6,-6,-1,6,6,6,1,6,6,6]
private theorem k962_13 : ClosedSkeleton12 w962_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_14 : List Int := [-1,-6,1,6,1,6,6,6,1,6,6,6]
private theorem k962_14 : ClosedSkeleton12 w962_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_15 : List Int := [1,6,6,-1,6,6,6,6,1,6,6,6]
private theorem k962_15 : ClosedSkeleton12 w962_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_16 : List Int := [1,6,6,1,6,6,6,6,1,6,6,6]
private theorem k962_16 : ClosedSkeleton12 w962_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w962_17 : List Int := [-1,-1,6,6,6,6,6,6,1,6,6,6]
private theorem k962_17 : ClosedSkeleton12 w962_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket962 : List (List Int) := [w962_0,w962_1,w962_2,w962_3,w962_4,w962_5,w962_6,w962_7,w962_8,w962_9,w962_10,w962_11,w962_12,w962_13,w962_14,w962_15,w962_16,w962_17]
private theorem cov962 : dfaShardWords suffix962 6 = bucket962 := by decide +kernel
theorem close962 (v : List Int) (hv : v ∈ dfaShardWords suffix962 6) : ClosedSkeleton12 v := by
  rw [cov962] at hv
  simp only [bucket962,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k962_0
  · exact hv.symm ▸ k962_1
  · exact hv.symm ▸ k962_2
  · exact hv.symm ▸ k962_3
  · exact hv.symm ▸ k962_4
  · exact hv.symm ▸ k962_5
  · exact hv.symm ▸ k962_6
  · exact hv.symm ▸ k962_7
  · exact hv.symm ▸ k962_8
  · exact hv.symm ▸ k962_9
  · exact hv.symm ▸ k962_10
  · exact hv.symm ▸ k962_11
  · exact hv.symm ▸ k962_12
  · exact hv.symm ▸ k962_13
  · exact hv.symm ▸ k962_14
  · exact hv.symm ▸ k962_15
  · exact hv.symm ▸ k962_16
  · exact hv.symm ▸ k962_17
#print axioms close962
end AK3.Cost13.Batch
