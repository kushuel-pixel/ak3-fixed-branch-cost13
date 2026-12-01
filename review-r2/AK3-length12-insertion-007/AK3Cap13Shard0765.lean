import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix765 : List Int := [1,1,1,-6,-1,6]
private def w765_0 : List Int := [-6,-6,-6,1,1,1,1,1,1,-6,-1,6]
private theorem k765_0 : ClosedSkeleton12 w765_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_1 : List Int := [6,6,6,1,1,1,1,1,1,-6,-1,6]
private theorem k765_1 : ClosedSkeleton12 w765_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_2 : List Int := [1,-6,-1,6,1,1,1,1,1,-6,-1,6]
private theorem k765_2 : ClosedSkeleton12 w765_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_2 28 (by decide +kernel))
private def w765_3 : List Int := [1,-6,1,6,1,1,1,1,1,-6,-1,6]
private theorem k765_3 : ClosedSkeleton12 w765_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_4 : List Int := [-6,1,1,-6,-6,1,1,1,1,-6,-1,6]
private theorem k765_4 : ClosedSkeleton12 w765_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_5 : List Int := [1,1,-6,-6,-6,1,1,1,1,-6,-1,6]
private theorem k765_5 : ClosedSkeleton12 w765_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_6 : List Int := [6,6,1,1,6,1,1,1,1,-6,-1,6]
private theorem k765_6 : ClosedSkeleton12 w765_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_7 : List Int := [1,1,6,6,6,1,1,1,1,-6,-1,6]
private theorem k765_7 : ClosedSkeleton12 w765_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_7 28 (by decide +kernel))
private def w765_8 : List Int := [6,-1,-6,-1,-1,-6,1,1,1,-6,-1,6]
private theorem k765_8 : ClosedSkeleton12 w765_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_9 : List Int := [6,-1,6,-1,-1,-6,1,1,1,-6,-1,6]
private theorem k765_9 : ClosedSkeleton12 w765_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_10 : List Int := [-6,-6,-1,-6,1,-6,1,1,1,-6,-1,6]
private theorem k765_10 : ClosedSkeleton12 w765_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 28 (by decide +kernel))
private def w765_11 : List Int := [-6,-6,-1,6,1,-6,1,1,1,-6,-1,6]
private theorem k765_11 : ClosedSkeleton12 w765_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_12 : List Int := [-6,-1,-1,-1,-6,-6,1,1,1,-6,-1,6]
private theorem k765_12 : ClosedSkeleton12 w765_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_12 28 (by decide +kernel))
private def w765_13 : List Int := [-6,1,1,1,-6,-6,1,1,1,-6,-1,6]
private theorem k765_13 : ClosedSkeleton12 w765_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_14 : List Int := [1,1,-6,1,-6,-6,1,1,1,-6,-1,6]
private theorem k765_14 : ClosedSkeleton12 w765_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_15 : List Int := [6,-1,-1,-1,6,6,1,1,1,-6,-1,6]
private theorem k765_15 : ClosedSkeleton12 w765_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_15 28 (by decide +kernel))
private def w765_16 : List Int := [6,1,1,1,6,6,1,1,1,-6,-1,6]
private theorem k765_16 : ClosedSkeleton12 w765_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_16 28 (by decide +kernel))
def bucket765 : List (List Int) := [w765_0,w765_1,w765_2,w765_3,w765_4,w765_5,w765_6,w765_7,w765_8,w765_9,w765_10,w765_11,w765_12,w765_13,w765_14,w765_15,w765_16]
private theorem cov765 : dfaShardWords suffix765 6 = bucket765 := by decide +kernel
theorem close765 (v : List Int) (hv : v ∈ dfaShardWords suffix765 6) : ClosedSkeleton12 v := by
  rw [cov765] at hv
  simp only [bucket765,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k765_0
  · exact hv.symm ▸ k765_1
  · exact hv.symm ▸ k765_2
  · exact hv.symm ▸ k765_3
  · exact hv.symm ▸ k765_4
  · exact hv.symm ▸ k765_5
  · exact hv.symm ▸ k765_6
  · exact hv.symm ▸ k765_7
  · exact hv.symm ▸ k765_8
  · exact hv.symm ▸ k765_9
  · exact hv.symm ▸ k765_10
  · exact hv.symm ▸ k765_11
  · exact hv.symm ▸ k765_12
  · exact hv.symm ▸ k765_13
  · exact hv.symm ▸ k765_14
  · exact hv.symm ▸ k765_15
  · exact hv.symm ▸ k765_16
#print axioms close765
end AK3.Cost13.Batch
