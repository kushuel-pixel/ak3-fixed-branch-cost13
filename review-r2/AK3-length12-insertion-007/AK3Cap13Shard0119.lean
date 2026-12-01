import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix119 : List Int := [6,-1,-6,1,-6,-1]
private def w119_0 : List Int := [-1,-6,-6,-6,-1,-1,6,-1,-6,1,-6,-1]
private theorem k119_0 : ClosedSkeleton12 w119_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_1 : List Int := [6,6,-1,6,-1,-1,6,-1,-6,1,-6,-1]
private theorem k119_1 : ClosedSkeleton12 w119_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_2 : List Int := [-1,6,6,6,-1,-1,6,-1,-6,1,-6,-1]
private theorem k119_2 : ClosedSkeleton12 w119_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_3 : List Int := [1,-6,-1,-6,-6,-1,6,-1,-6,1,-6,-1]
private theorem k119_3 : ClosedSkeleton12 w119_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_4 : List Int := [1,-6,1,-6,-6,-1,6,-1,-6,1,-6,-1]
private theorem k119_4 : ClosedSkeleton12 w119_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 28 (by decide +kernel))
private def w119_5 : List Int := [-1,-1,-6,-1,6,-1,6,-1,-6,1,-6,-1]
private theorem k119_5 : ClosedSkeleton12 w119_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 28 (by decide +kernel))
private def w119_6 : List Int := [-1,-1,-6,1,6,-1,6,-1,-6,1,-6,-1]
private theorem k119_6 : ClosedSkeleton12 w119_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_6 28 (by decide +kernel))
private def w119_7 : List Int := [1,-6,-6,-6,1,1,6,-1,-6,1,-6,-1]
private theorem k119_7 : ClosedSkeleton12 w119_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_7 28 (by decide +kernel))
private def w119_8 : List Int := [1,6,6,6,1,1,6,-1,-6,1,-6,-1]
private theorem k119_8 : ClosedSkeleton12 w119_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_8 28 (by decide +kernel))
private def w119_9 : List Int := [6,6,-1,-1,-1,6,6,-1,-6,1,-6,-1]
private theorem k119_9 : ClosedSkeleton12 w119_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_10 : List Int := [-1,6,6,-1,-1,6,6,-1,-6,1,-6,-1]
private theorem k119_10 : ClosedSkeleton12 w119_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_11 : List Int := [6,6,1,1,1,6,6,-1,-6,1,-6,-1]
private theorem k119_11 : ClosedSkeleton12 w119_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_12 : List Int := [1,1,6,6,1,6,6,-1,-6,1,-6,-1]
private theorem k119_12 : ClosedSkeleton12 w119_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_13 : List Int := [6,-1,-6,1,6,6,6,-1,-6,1,-6,-1]
private theorem k119_13 : ClosedSkeleton12 w119_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_14 : List Int := [6,-1,6,1,6,6,6,-1,-6,1,-6,-1]
private theorem k119_14 : ClosedSkeleton12 w119_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_15 : List Int := [-1,-1,-1,6,6,6,6,-1,-6,1,-6,-1]
private theorem k119_15 : ClosedSkeleton12 w119_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_16 : List Int := [1,1,1,6,6,6,6,-1,-6,1,-6,-1]
private theorem k119_16 : ClosedSkeleton12 w119_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 28 (by decide +kernel))
def bucket119 : List (List Int) := [w119_0,w119_1,w119_2,w119_3,w119_4,w119_5,w119_6,w119_7,w119_8,w119_9,w119_10,w119_11,w119_12,w119_13,w119_14,w119_15,w119_16]
private theorem cov119 : dfaShardWords suffix119 6 = bucket119 := by decide +kernel
theorem close119 (v : List Int) (hv : v ∈ dfaShardWords suffix119 6) : ClosedSkeleton12 v := by
  rw [cov119] at hv
  simp only [bucket119,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k119_0
  · exact hv.symm ▸ k119_1
  · exact hv.symm ▸ k119_2
  · exact hv.symm ▸ k119_3
  · exact hv.symm ▸ k119_4
  · exact hv.symm ▸ k119_5
  · exact hv.symm ▸ k119_6
  · exact hv.symm ▸ k119_7
  · exact hv.symm ▸ k119_8
  · exact hv.symm ▸ k119_9
  · exact hv.symm ▸ k119_10
  · exact hv.symm ▸ k119_11
  · exact hv.symm ▸ k119_12
  · exact hv.symm ▸ k119_13
  · exact hv.symm ▸ k119_14
  · exact hv.symm ▸ k119_15
  · exact hv.symm ▸ k119_16
#print axioms close119
end AK3.Cost13.Batch
