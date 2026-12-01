import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix556 : List Int := [1,6,1,6,-1,-6]
private def w556_0 : List Int := [-1,-6,-6,-6,1,1,1,6,1,6,-1,-6]
private theorem k556_0 : ClosedSkeleton12 w556_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_1 : List Int := [6,6,-1,6,1,1,1,6,1,6,-1,-6]
private theorem k556_1 : ClosedSkeleton12 w556_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_2 : List Int := [-1,6,6,6,1,1,1,6,1,6,-1,-6]
private theorem k556_2 : ClosedSkeleton12 w556_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_3 : List Int := [6,-1,-1,-1,-6,1,1,6,1,6,-1,-6]
private theorem k556_3 : ClosedSkeleton12 w556_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_3 28 (by decide +kernel))
private def w556_4 : List Int := [6,1,1,1,-6,1,1,6,1,6,-1,-6]
private theorem k556_4 : ClosedSkeleton12 w556_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_4 28 (by decide +kernel))
private def w556_5 : List Int := [-1,-6,1,-6,-6,1,1,6,1,6,-1,-6]
private theorem k556_5 : ClosedSkeleton12 w556_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_5 28 (by decide +kernel))
private def w556_6 : List Int := [-6,-1,-1,-1,6,1,1,6,1,6,-1,-6]
private theorem k556_6 : ClosedSkeleton12 w556_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_6 28 (by decide +kernel))
private def w556_7 : List Int := [-6,1,1,1,6,1,1,6,1,6,-1,-6]
private theorem k556_7 : ClosedSkeleton12 w556_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_8 : List Int := [1,1,-6,1,6,1,1,6,1,6,-1,-6]
private theorem k556_8 : ClosedSkeleton12 w556_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_9 : List Int := [6,-1,-1,6,-1,-6,1,6,1,6,-1,-6]
private theorem k556_9 : ClosedSkeleton12 w556_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_10 : List Int := [1,-6,-1,-1,-6,-6,1,6,1,6,-1,-6]
private theorem k556_10 : ClosedSkeleton12 w556_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_11 : List Int := [1,-6,1,1,-6,-6,1,6,1,6,-1,-6]
private theorem k556_11 : ClosedSkeleton12 w556_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_12 : List Int := [1,6,6,-1,-1,6,1,6,1,6,-1,-6]
private theorem k556_12 : ClosedSkeleton12 w556_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_13 : List Int := [-1,-1,6,6,-1,6,1,6,1,6,-1,-6]
private theorem k556_13 : ClosedSkeleton12 w556_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w556_14 : List Int := [1,6,6,1,1,6,1,6,1,6,-1,-6]
private theorem k556_14 : ClosedSkeleton12 w556_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_14 28 (by decide +kernel))
private def w556_15 : List Int := [-1,-1,6,6,1,6,1,6,1,6,-1,-6]
private theorem k556_15 : ClosedSkeleton12 w556_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w556_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_15 28 (by decide +kernel))
private def w556_16 : List Int := [6,1,6,-1,6,6,1,6,1,6,-1,-6]
private theorem k556_16 : ClosedSkeleton12 w556_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w556_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w556_16 28 (by decide +kernel))
def bucket556 : List (List Int) := [w556_0,w556_1,w556_2,w556_3,w556_4,w556_5,w556_6,w556_7,w556_8,w556_9,w556_10,w556_11,w556_12,w556_13,w556_14,w556_15,w556_16]
private theorem cov556 : dfaShardWords suffix556 6 = bucket556 := by decide +kernel
theorem close556 (v : List Int) (hv : v ∈ dfaShardWords suffix556 6) : ClosedSkeleton12 v := by
  rw [cov556] at hv
  simp only [bucket556,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k556_0
  · exact hv.symm ▸ k556_1
  · exact hv.symm ▸ k556_2
  · exact hv.symm ▸ k556_3
  · exact hv.symm ▸ k556_4
  · exact hv.symm ▸ k556_5
  · exact hv.symm ▸ k556_6
  · exact hv.symm ▸ k556_7
  · exact hv.symm ▸ k556_8
  · exact hv.symm ▸ k556_9
  · exact hv.symm ▸ k556_10
  · exact hv.symm ▸ k556_11
  · exact hv.symm ▸ k556_12
  · exact hv.symm ▸ k556_13
  · exact hv.symm ▸ k556_14
  · exact hv.symm ▸ k556_15
  · exact hv.symm ▸ k556_16
#print axioms close556
end AK3.Cost13.Batch
