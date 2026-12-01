import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix457 : List Int := [1,6,6,1,6,1]
private def w457_0 : List Int := [-6,-6,-6,1,1,1,1,6,6,1,6,1]
private theorem k457_0 : ClosedSkeleton12 w457_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_1 : List Int := [6,6,6,1,1,1,1,6,6,1,6,1]
private theorem k457_1 : ClosedSkeleton12 w457_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_2 : List Int := [1,-6,-1,6,1,1,1,6,6,1,6,1]
private theorem k457_2 : ClosedSkeleton12 w457_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_3 : List Int := [1,-6,1,6,1,1,1,6,6,1,6,1]
private theorem k457_3 : ClosedSkeleton12 w457_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_4 : List Int := [-6,1,1,-6,-6,1,1,6,6,1,6,1]
private theorem k457_4 : ClosedSkeleton12 w457_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_4 28 (by decide +kernel))
private def w457_5 : List Int := [1,1,-6,-6,-6,1,1,6,6,1,6,1]
private theorem k457_5 : ClosedSkeleton12 w457_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_5 28 (by decide +kernel))
private def w457_6 : List Int := [6,6,1,1,6,1,1,6,6,1,6,1]
private theorem k457_6 : ClosedSkeleton12 w457_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_7 : List Int := [1,1,6,6,6,1,1,6,6,1,6,1]
private theorem k457_7 : ClosedSkeleton12 w457_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_8 : List Int := [6,-1,-6,-1,-1,-6,1,6,6,1,6,1]
private theorem k457_8 : ClosedSkeleton12 w457_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_8 28 (by decide +kernel))
private def w457_9 : List Int := [6,-1,6,-1,-1,-6,1,6,6,1,6,1]
private theorem k457_9 : ClosedSkeleton12 w457_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_10 : List Int := [-6,-6,-1,-6,1,-6,1,6,6,1,6,1]
private theorem k457_10 : ClosedSkeleton12 w457_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_11 : List Int := [-6,-6,-1,6,1,-6,1,6,6,1,6,1]
private theorem k457_11 : ClosedSkeleton12 w457_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_12 : List Int := [-6,-1,-1,-1,-6,-6,1,6,6,1,6,1]
private theorem k457_12 : ClosedSkeleton12 w457_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_13 : List Int := [-6,1,1,1,-6,-6,1,6,6,1,6,1]
private theorem k457_13 : ClosedSkeleton12 w457_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_13 28 (by decide +kernel))
private def w457_14 : List Int := [1,1,-6,1,-6,-6,1,6,6,1,6,1]
private theorem k457_14 : ClosedSkeleton12 w457_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w457_14 28 (by decide +kernel))
private def w457_15 : List Int := [6,-1,-1,-1,6,6,1,6,6,1,6,1]
private theorem k457_15 : ClosedSkeleton12 w457_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w457_16 : List Int := [6,1,1,1,6,6,1,6,6,1,6,1]
private theorem k457_16 : ClosedSkeleton12 w457_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w457_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w457_16 28 (by decide +kernel))
def bucket457 : List (List Int) := [w457_0,w457_1,w457_2,w457_3,w457_4,w457_5,w457_6,w457_7,w457_8,w457_9,w457_10,w457_11,w457_12,w457_13,w457_14,w457_15,w457_16]
private theorem cov457 : dfaShardWords suffix457 6 = bucket457 := by decide +kernel
theorem close457 (v : List Int) (hv : v ∈ dfaShardWords suffix457 6) : ClosedSkeleton12 v := by
  rw [cov457] at hv
  simp only [bucket457,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k457_0
  · exact hv.symm ▸ k457_1
  · exact hv.symm ▸ k457_2
  · exact hv.symm ▸ k457_3
  · exact hv.symm ▸ k457_4
  · exact hv.symm ▸ k457_5
  · exact hv.symm ▸ k457_6
  · exact hv.symm ▸ k457_7
  · exact hv.symm ▸ k457_8
  · exact hv.symm ▸ k457_9
  · exact hv.symm ▸ k457_10
  · exact hv.symm ▸ k457_11
  · exact hv.symm ▸ k457_12
  · exact hv.symm ▸ k457_13
  · exact hv.symm ▸ k457_14
  · exact hv.symm ▸ k457_15
  · exact hv.symm ▸ k457_16
#print axioms close457
end AK3.Cost13.Batch
