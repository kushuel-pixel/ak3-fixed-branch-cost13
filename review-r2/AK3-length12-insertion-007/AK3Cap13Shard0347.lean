import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix347 : List Int := [6,1,6,-1,-6,1]
private def w347_0 : List Int := [-1,-6,-6,-6,-1,-1,6,1,6,-1,-6,1]
private theorem k347_0 : ClosedSkeleton12 w347_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_1 : List Int := [6,6,-1,6,-1,-1,6,1,6,-1,-6,1]
private theorem k347_1 : ClosedSkeleton12 w347_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_2 : List Int := [-1,6,6,6,-1,-1,6,1,6,-1,-6,1]
private theorem k347_2 : ClosedSkeleton12 w347_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_3 : List Int := [1,-6,-1,-6,-6,-1,6,1,6,-1,-6,1]
private theorem k347_3 : ClosedSkeleton12 w347_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_3 28 (by decide +kernel))
private def w347_4 : List Int := [1,-6,1,-6,-6,-1,6,1,6,-1,-6,1]
private theorem k347_4 : ClosedSkeleton12 w347_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_5 : List Int := [-1,-1,-6,-1,6,-1,6,1,6,-1,-6,1]
private theorem k347_5 : ClosedSkeleton12 w347_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_6 : List Int := [-1,-1,-6,1,6,-1,6,1,6,-1,-6,1]
private theorem k347_6 : ClosedSkeleton12 w347_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w347_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 28 (by decide +kernel))
private def w347_7 : List Int := [1,-6,-6,-6,1,1,6,1,6,-1,-6,1]
private theorem k347_7 : ClosedSkeleton12 w347_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_8 : List Int := [1,6,6,6,1,1,6,1,6,-1,-6,1]
private theorem k347_8 : ClosedSkeleton12 w347_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w347_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 28 (by decide +kernel))
private def w347_9 : List Int := [6,6,-1,-1,-1,6,6,1,6,-1,-6,1]
private theorem k347_9 : ClosedSkeleton12 w347_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_10 : List Int := [-1,6,6,-1,-1,6,6,1,6,-1,-6,1]
private theorem k347_10 : ClosedSkeleton12 w347_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_11 : List Int := [6,6,1,1,1,6,6,1,6,-1,-6,1]
private theorem k347_11 : ClosedSkeleton12 w347_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_12 : List Int := [1,1,6,6,1,6,6,1,6,-1,-6,1]
private theorem k347_12 : ClosedSkeleton12 w347_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_13 : List Int := [6,-1,-6,1,6,6,6,1,6,-1,-6,1]
private theorem k347_13 : ClosedSkeleton12 w347_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_13 28 (by decide +kernel))
private def w347_14 : List Int := [6,-1,6,1,6,6,6,1,6,-1,-6,1]
private theorem k347_14 : ClosedSkeleton12 w347_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_15 : List Int := [-1,-1,-1,6,6,6,6,1,6,-1,-6,1]
private theorem k347_15 : ClosedSkeleton12 w347_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_16 : List Int := [1,1,1,6,6,6,6,1,6,-1,-6,1]
private theorem k347_16 : ClosedSkeleton12 w347_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket347 : List (List Int) := [w347_0,w347_1,w347_2,w347_3,w347_4,w347_5,w347_6,w347_7,w347_8,w347_9,w347_10,w347_11,w347_12,w347_13,w347_14,w347_15,w347_16]
private theorem cov347 : dfaShardWords suffix347 6 = bucket347 := by decide +kernel
theorem close347 (v : List Int) (hv : v ∈ dfaShardWords suffix347 6) : ClosedSkeleton12 v := by
  rw [cov347] at hv
  simp only [bucket347,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k347_0
  · exact hv.symm ▸ k347_1
  · exact hv.symm ▸ k347_2
  · exact hv.symm ▸ k347_3
  · exact hv.symm ▸ k347_4
  · exact hv.symm ▸ k347_5
  · exact hv.symm ▸ k347_6
  · exact hv.symm ▸ k347_7
  · exact hv.symm ▸ k347_8
  · exact hv.symm ▸ k347_9
  · exact hv.symm ▸ k347_10
  · exact hv.symm ▸ k347_11
  · exact hv.symm ▸ k347_12
  · exact hv.symm ▸ k347_13
  · exact hv.symm ▸ k347_14
  · exact hv.symm ▸ k347_15
  · exact hv.symm ▸ k347_16
#print axioms close347
end AK3.Cost13.Batch
