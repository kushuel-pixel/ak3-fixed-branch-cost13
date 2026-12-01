import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix691 : List Int := [1,-6,-6,1,-6,-6]
private def w691_0 : List Int := [6,6,1,-6,1,1,1,-6,-6,1,-6,-6]
private theorem k691_0 : ClosedSkeleton12 w691_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_1 : List Int := [1,6,1,-6,-6,1,1,-6,-6,1,-6,-6]
private theorem k691_1 : ClosedSkeleton12 w691_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_2 : List Int := [-1,-1,6,1,6,1,1,-6,-6,1,-6,-6]
private theorem k691_2 : ClosedSkeleton12 w691_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_2 28 (by decide +kernel))
private def w691_3 : List Int := [-6,1,1,-6,-1,-6,1,-6,-6,1,-6,-6]
private theorem k691_3 : ClosedSkeleton12 w691_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 28 (by decide +kernel))
private def w691_4 : List Int := [1,1,-6,-6,-1,-6,1,-6,-6,1,-6,-6]
private theorem k691_4 : ClosedSkeleton12 w691_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_4 28 (by decide +kernel))
private def w691_5 : List Int := [-1,-6,-6,1,1,-6,1,-6,-6,1,-6,-6]
private theorem k691_5 : ClosedSkeleton12 w691_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_5 28 (by decide +kernel))
private def w691_6 : List Int := [1,6,1,1,-6,-6,1,-6,-6,1,-6,-6]
private theorem k691_6 : ClosedSkeleton12 w691_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_7 : List Int := [6,1,6,1,-6,-6,1,-6,-6,1,-6,-6]
private theorem k691_7 : ClosedSkeleton12 w691_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_8 : List Int := [-1,-1,-6,-6,-1,6,1,-6,-6,1,-6,-6]
private theorem k691_8 : ClosedSkeleton12 w691_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_9 : List Int := [1,-6,-6,1,1,6,1,-6,-6,1,-6,-6]
private theorem k691_9 : ClosedSkeleton12 w691_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_10 : List Int := [6,-1,-1,6,1,6,1,-6,-6,1,-6,-6]
private theorem k691_10 : ClosedSkeleton12 w691_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_11 : List Int := [-6,-1,-6,-1,6,6,1,-6,-6,1,-6,-6]
private theorem k691_11 : ClosedSkeleton12 w691_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_12 : List Int := [-1,6,1,1,6,6,1,-6,-6,1,-6,-6]
private theorem k691_12 : ClosedSkeleton12 w691_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket691 : List (List Int) := [w691_0,w691_1,w691_2,w691_3,w691_4,w691_5,w691_6,w691_7,w691_8,w691_9,w691_10,w691_11,w691_12]
private theorem cov691 : dfaShardWords suffix691 6 = bucket691 := by decide +kernel
theorem close691 (v : List Int) (hv : v ∈ dfaShardWords suffix691 6) : ClosedSkeleton12 v := by
  rw [cov691] at hv
  simp only [bucket691,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k691_0
  · exact hv.symm ▸ k691_1
  · exact hv.symm ▸ k691_2
  · exact hv.symm ▸ k691_3
  · exact hv.symm ▸ k691_4
  · exact hv.symm ▸ k691_5
  · exact hv.symm ▸ k691_6
  · exact hv.symm ▸ k691_7
  · exact hv.symm ▸ k691_8
  · exact hv.symm ▸ k691_9
  · exact hv.symm ▸ k691_10
  · exact hv.symm ▸ k691_11
  · exact hv.symm ▸ k691_12
#print axioms close691
end AK3.Cost13.Batch
