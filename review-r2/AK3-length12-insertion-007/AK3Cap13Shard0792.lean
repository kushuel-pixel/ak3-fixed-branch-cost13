import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix792 : List Int := [1,1,1,6,-1,6]
private def w792_0 : List Int := [1,6,1,-6,1,1,1,1,1,6,-1,6]
private theorem k792_0 : ClosedSkeleton12 w792_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_1 : List Int := [-6,-6,1,1,-6,1,1,1,1,6,-1,6]
private theorem k792_1 : ClosedSkeleton12 w792_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_1 28 (by decide +kernel))
private def w792_2 : List Int := [6,1,1,-6,-6,1,1,1,1,6,-1,6]
private theorem k792_2 : ClosedSkeleton12 w792_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 28 (by decide +kernel))
private def w792_3 : List Int := [-6,-6,1,1,6,1,1,1,1,6,-1,6]
private theorem k792_3 : ClosedSkeleton12 w792_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_4 : List Int := [6,1,1,6,6,1,1,1,1,6,-1,6]
private theorem k792_4 : ClosedSkeleton12 w792_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_5 : List Int := [-6,-1,6,-1,-1,6,1,1,1,6,-1,6]
private theorem k792_5 : ClosedSkeleton12 w792_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_6 : List Int := [1,-6,-6,-6,-1,6,1,1,1,6,-1,6]
private theorem k792_6 : ClosedSkeleton12 w792_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_7 : List Int := [1,6,6,6,-1,6,1,1,1,6,-1,6]
private theorem k792_7 : ClosedSkeleton12 w792_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 28 (by decide +kernel))
private def w792_8 : List Int := [-1,-6,-6,-6,1,6,1,1,1,6,-1,6]
private theorem k792_8 : ClosedSkeleton12 w792_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_8 28 (by decide +kernel))
private def w792_9 : List Int := [6,6,-1,6,1,6,1,1,1,6,-1,6]
private theorem k792_9 : ClosedSkeleton12 w792_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_10 : List Int := [-1,6,6,6,1,6,1,1,1,6,-1,6]
private theorem k792_10 : ClosedSkeleton12 w792_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_11 : List Int := [-6,-1,-1,-1,6,6,1,1,1,6,-1,6]
private theorem k792_11 : ClosedSkeleton12 w792_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_12 : List Int := [-6,1,1,1,6,6,1,1,1,6,-1,6]
private theorem k792_12 : ClosedSkeleton12 w792_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_12 28 (by decide +kernel))
private def w792_13 : List Int := [1,1,-6,1,6,6,1,1,1,6,-1,6]
private theorem k792_13 : ClosedSkeleton12 w792_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_13 28 (by decide +kernel))
def bucket792 : List (List Int) := [w792_0,w792_1,w792_2,w792_3,w792_4,w792_5,w792_6,w792_7,w792_8,w792_9,w792_10,w792_11,w792_12,w792_13]
private theorem cov792 : dfaShardWords suffix792 6 = bucket792 := by decide +kernel
theorem close792 (v : List Int) (hv : v ∈ dfaShardWords suffix792 6) : ClosedSkeleton12 v := by
  rw [cov792] at hv
  simp only [bucket792,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k792_0
  · exact hv.symm ▸ k792_1
  · exact hv.symm ▸ k792_2
  · exact hv.symm ▸ k792_3
  · exact hv.symm ▸ k792_4
  · exact hv.symm ▸ k792_5
  · exact hv.symm ▸ k792_6
  · exact hv.symm ▸ k792_7
  · exact hv.symm ▸ k792_8
  · exact hv.symm ▸ k792_9
  · exact hv.symm ▸ k792_10
  · exact hv.symm ▸ k792_11
  · exact hv.symm ▸ k792_12
  · exact hv.symm ▸ k792_13
#print axioms close792
end AK3.Cost13.Batch
