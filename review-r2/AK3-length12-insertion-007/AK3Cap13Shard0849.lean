import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix849 : List Int := [-1,-6,1,-6,1,6]
private def w849_0 : List Int := [6,1,-6,-1,-1,-1,-1,-6,1,-6,1,6]
private theorem k849_0 : ClosedSkeleton12 w849_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_0 28 (by decide +kernel))
private def w849_1 : List Int := [6,6,1,-6,-1,-1,-1,-6,1,-6,1,6]
private theorem k849_1 : ClosedSkeleton12 w849_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w849_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_1 28 (by decide +kernel))
private def w849_2 : List Int := [1,1,6,-1,-6,-1,-1,-6,1,-6,1,6]
private theorem k849_2 : ClosedSkeleton12 w849_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_3 : List Int := [1,6,-1,-6,-6,-1,-1,-6,1,-6,1,6]
private theorem k849_3 : ClosedSkeleton12 w849_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_3 28 (by decide +kernel))
private def w849_4 : List Int := [-1,-1,6,-1,6,-1,-1,-6,1,-6,1,6]
private theorem k849_4 : ClosedSkeleton12 w849_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_5 : List Int := [-1,6,-1,6,6,-1,-1,-6,1,-6,1,6]
private theorem k849_5 : ClosedSkeleton12 w849_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_6 : List Int := [6,1,1,-6,-1,-6,-1,-6,1,-6,1,6]
private theorem k849_6 : ClosedSkeleton12 w849_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w849_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w849_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_6 28 (by decide +kernel))
private def w849_7 : List Int := [6,1,1,6,-1,-6,-1,-6,1,-6,1,6]
private theorem k849_7 : ClosedSkeleton12 w849_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w849_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w849_7 28 (by decide +kernel))
private def w849_8 : List Int := [6,6,6,6,1,-6,-1,-6,1,-6,1,6]
private theorem k849_8 : ClosedSkeleton12 w849_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_9 : List Int := [1,6,-1,-1,-6,-6,-1,-6,1,-6,1,6]
private theorem k849_9 : ClosedSkeleton12 w849_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_10 : List Int := [1,-6,-6,-1,-1,6,-1,-6,1,-6,1,6]
private theorem k849_10 : ClosedSkeleton12 w849_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_11 : List Int := [-1,-1,-6,-6,1,6,-1,-6,1,-6,1,6]
private theorem k849_11 : ClosedSkeleton12 w849_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_12 : List Int := [6,-1,-6,-1,6,6,-1,-6,1,-6,1,6]
private theorem k849_12 : ClosedSkeleton12 w849_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w849_13 : List Int := [6,-1,6,-1,6,6,-1,-6,1,-6,1,6]
private theorem k849_13 : ClosedSkeleton12 w849_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket849 : List (List Int) := [w849_0,w849_1,w849_2,w849_3,w849_4,w849_5,w849_6,w849_7,w849_8,w849_9,w849_10,w849_11,w849_12,w849_13]
private theorem cov849 : dfaShardWords suffix849 6 = bucket849 := by decide +kernel
theorem close849 (v : List Int) (hv : v ∈ dfaShardWords suffix849 6) : ClosedSkeleton12 v := by
  rw [cov849] at hv
  simp only [bucket849,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k849_0
  · exact hv.symm ▸ k849_1
  · exact hv.symm ▸ k849_2
  · exact hv.symm ▸ k849_3
  · exact hv.symm ▸ k849_4
  · exact hv.symm ▸ k849_5
  · exact hv.symm ▸ k849_6
  · exact hv.symm ▸ k849_7
  · exact hv.symm ▸ k849_8
  · exact hv.symm ▸ k849_9
  · exact hv.symm ▸ k849_10
  · exact hv.symm ▸ k849_11
  · exact hv.symm ▸ k849_12
  · exact hv.symm ▸ k849_13
#print axioms close849
end AK3.Cost13.Batch
