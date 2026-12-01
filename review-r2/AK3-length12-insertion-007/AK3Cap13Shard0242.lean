import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix242 : List Int := [6,6,6,6,6,-1]
private def w242_0 : List Int := [6,-1,-6,-6,-1,-1,6,6,6,6,6,-1]
private theorem k242_0 : ClosedSkeleton12 w242_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_1 : List Int := [6,-1,6,6,-1,-1,6,6,6,6,6,-1]
private theorem k242_1 : ClosedSkeleton12 w242_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_1 28 (by decide +kernel))
private def w242_2 : List Int := [1,-6,-6,1,-6,-1,6,6,6,6,6,-1]
private theorem k242_2 : ClosedSkeleton12 w242_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_3 : List Int := [1,6,1,-6,1,1,6,6,6,6,6,-1]
private theorem k242_3 : ClosedSkeleton12 w242_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_4 : List Int := [-6,-6,1,1,-6,1,6,6,6,6,6,-1]
private theorem k242_4 : ClosedSkeleton12 w242_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_4 28 (by decide +kernel))
private def w242_5 : List Int := [6,1,1,-6,-6,1,6,6,6,6,6,-1]
private theorem k242_5 : ClosedSkeleton12 w242_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w242_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_5 28 (by decide +kernel))
private def w242_6 : List Int := [-6,-6,1,1,6,1,6,6,6,6,6,-1]
private theorem k242_6 : ClosedSkeleton12 w242_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_7 : List Int := [6,1,1,6,6,1,6,6,6,6,6,-1]
private theorem k242_7 : ClosedSkeleton12 w242_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_8 : List Int := [-6,-1,6,-1,-1,6,6,6,6,6,6,-1]
private theorem k242_8 : ClosedSkeleton12 w242_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w242_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 28 (by decide +kernel))
private def w242_9 : List Int := [1,-6,-6,-6,-1,6,6,6,6,6,6,-1]
private theorem k242_9 : ClosedSkeleton12 w242_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_10 : List Int := [1,6,6,6,-1,6,6,6,6,6,6,-1]
private theorem k242_10 : ClosedSkeleton12 w242_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_11 : List Int := [-1,-6,-6,-6,1,6,6,6,6,6,6,-1]
private theorem k242_11 : ClosedSkeleton12 w242_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_12 : List Int := [6,6,-1,6,1,6,6,6,6,6,6,-1]
private theorem k242_12 : ClosedSkeleton12 w242_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_13 : List Int := [-1,6,6,6,1,6,6,6,6,6,6,-1]
private theorem k242_13 : ClosedSkeleton12 w242_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_14 : List Int := [-6,-1,-1,-1,6,6,6,6,6,6,6,-1]
private theorem k242_14 : ClosedSkeleton12 w242_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_15 : List Int := [-6,1,1,1,6,6,6,6,6,6,6,-1]
private theorem k242_15 : ClosedSkeleton12 w242_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 28 (by decide +kernel))
private def w242_16 : List Int := [1,1,-6,1,6,6,6,6,6,6,6,-1]
private theorem k242_16 : ClosedSkeleton12 w242_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_16 28 (by decide +kernel))
def bucket242 : List (List Int) := [w242_0,w242_1,w242_2,w242_3,w242_4,w242_5,w242_6,w242_7,w242_8,w242_9,w242_10,w242_11,w242_12,w242_13,w242_14,w242_15,w242_16]
private theorem cov242 : dfaShardWords suffix242 6 = bucket242 := by decide +kernel
theorem close242 (v : List Int) (hv : v ∈ dfaShardWords suffix242 6) : ClosedSkeleton12 v := by
  rw [cov242] at hv
  simp only [bucket242,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k242_0
  · exact hv.symm ▸ k242_1
  · exact hv.symm ▸ k242_2
  · exact hv.symm ▸ k242_3
  · exact hv.symm ▸ k242_4
  · exact hv.symm ▸ k242_5
  · exact hv.symm ▸ k242_6
  · exact hv.symm ▸ k242_7
  · exact hv.symm ▸ k242_8
  · exact hv.symm ▸ k242_9
  · exact hv.symm ▸ k242_10
  · exact hv.symm ▸ k242_11
  · exact hv.symm ▸ k242_12
  · exact hv.symm ▸ k242_13
  · exact hv.symm ▸ k242_14
  · exact hv.symm ▸ k242_15
  · exact hv.symm ▸ k242_16
#print axioms close242
end AK3.Cost13.Batch
