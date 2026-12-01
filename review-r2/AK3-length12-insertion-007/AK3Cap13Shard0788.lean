import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix788 : List Int := [-6,-6,-1,6,-1,6]
private def w788_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,-6,-1,6,-1,6]
private theorem k788_0 : ClosedSkeleton12 w788_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_1 : List Int := [-6,1,6,6,-1,-1,-6,-6,-1,6,-1,6]
private theorem k788_1 : ClosedSkeleton12 w788_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,-6,-1,6,-1,6]
private theorem k788_2 : ClosedSkeleton12 w788_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_2 28 (by decide +kernel))
private def w788_3 : List Int := [1,-6,-6,-1,6,-1,-6,-6,-1,6,-1,6]
private theorem k788_3 : ClosedSkeleton12 w788_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_4 : List Int := [-1,6,-1,-6,1,1,-6,-6,-1,6,-1,6]
private theorem k788_4 : ClosedSkeleton12 w788_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_5 : List Int := [1,6,-1,6,1,1,-6,-6,-1,6,-1,6]
private theorem k788_5 : ClosedSkeleton12 w788_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_6 : List Int := [6,6,-1,-1,-6,1,-6,-6,-1,6,-1,6]
private theorem k788_6 : ClosedSkeleton12 w788_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_7 : List Int := [-1,6,6,-1,-6,1,-6,-6,-1,6,-1,6]
private theorem k788_7 : ClosedSkeleton12 w788_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_8 : List Int := [-6,-1,-1,6,6,1,-6,-6,-1,6,-1,6]
private theorem k788_8 : ClosedSkeleton12 w788_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,-6,-1,6,-1,6]
private theorem k788_9 : ClosedSkeleton12 w788_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_10 : List Int := [-6,-6,-1,6,-1,-6,-6,-6,-1,6,-1,6]
private theorem k788_10 : ClosedSkeleton12 w788_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_11 : List Int := [6,-1,-6,1,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_11 : ClosedSkeleton12 w788_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_11 28 (by decide +kernel))
private def w788_12 : List Int := [6,-1,6,1,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_12 : ClosedSkeleton12 w788_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_13 : List Int := [-1,-1,-1,6,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_13 : ClosedSkeleton12 w788_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_14 : List Int := [1,1,1,6,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_14 : ClosedSkeleton12 w788_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_14 28 (by decide +kernel))
private def w788_15 : List Int := [-1,-1,6,1,-6,-6,-6,-6,-1,6,-1,6]
private theorem k788_15 : ClosedSkeleton12 w788_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_15 28 (by decide +kernel))
private def w788_16 : List Int := [6,1,-6,-6,-6,-6,-6,-6,-1,6,-1,6]
private theorem k788_16 : ClosedSkeleton12 w788_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket788 : List (List Int) := [w788_0,w788_1,w788_2,w788_3,w788_4,w788_5,w788_6,w788_7,w788_8,w788_9,w788_10,w788_11,w788_12,w788_13,w788_14,w788_15,w788_16]
private theorem cov788 : dfaShardWords suffix788 6 = bucket788 := by decide +kernel
theorem close788 (v : List Int) (hv : v ∈ dfaShardWords suffix788 6) : ClosedSkeleton12 v := by
  rw [cov788] at hv
  simp only [bucket788,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k788_0
  · exact hv.symm ▸ k788_1
  · exact hv.symm ▸ k788_2
  · exact hv.symm ▸ k788_3
  · exact hv.symm ▸ k788_4
  · exact hv.symm ▸ k788_5
  · exact hv.symm ▸ k788_6
  · exact hv.symm ▸ k788_7
  · exact hv.symm ▸ k788_8
  · exact hv.symm ▸ k788_9
  · exact hv.symm ▸ k788_10
  · exact hv.symm ▸ k788_11
  · exact hv.symm ▸ k788_12
  · exact hv.symm ▸ k788_13
  · exact hv.symm ▸ k788_14
  · exact hv.symm ▸ k788_15
  · exact hv.symm ▸ k788_16
#print axioms close788
end AK3.Cost13.Batch
