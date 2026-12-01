import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix166 : List Int := [1,-6,-1,-1,6,-1]
private def w166_0 : List Int := [-1,-6,-6,-6,1,1,1,-6,-1,-1,6,-1]
private theorem k166_0 : ClosedSkeleton12 w166_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_1 : List Int := [6,6,-1,6,1,1,1,-6,-1,-1,6,-1]
private theorem k166_1 : ClosedSkeleton12 w166_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_2 : List Int := [-1,6,6,6,1,1,1,-6,-1,-1,6,-1]
private theorem k166_2 : ClosedSkeleton12 w166_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_2 28 (by decide +kernel))
private def w166_3 : List Int := [6,-1,-1,-1,-6,1,1,-6,-1,-1,6,-1]
private theorem k166_3 : ClosedSkeleton12 w166_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_3 28 (by decide +kernel))
private def w166_4 : List Int := [6,1,1,1,-6,1,1,-6,-1,-1,6,-1]
private theorem k166_4 : ClosedSkeleton12 w166_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_5 : List Int := [-1,-6,1,-6,-6,1,1,-6,-1,-1,6,-1]
private theorem k166_5 : ClosedSkeleton12 w166_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_6 : List Int := [-6,-1,-1,-1,6,1,1,-6,-1,-1,6,-1]
private theorem k166_6 : ClosedSkeleton12 w166_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_7 : List Int := [-6,1,1,1,6,1,1,-6,-1,-1,6,-1]
private theorem k166_7 : ClosedSkeleton12 w166_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_8 : List Int := [1,1,-6,1,6,1,1,-6,-1,-1,6,-1]
private theorem k166_8 : ClosedSkeleton12 w166_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_9 : List Int := [6,-1,-1,6,-1,-6,1,-6,-1,-1,6,-1]
private theorem k166_9 : ClosedSkeleton12 w166_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_9 28 (by decide +kernel))
private def w166_10 : List Int := [1,-6,-1,-1,-6,-6,1,-6,-1,-1,6,-1]
private theorem k166_10 : ClosedSkeleton12 w166_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_11 : List Int := [1,-6,1,1,-6,-6,1,-6,-1,-1,6,-1]
private theorem k166_11 : ClosedSkeleton12 w166_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_12 : List Int := [1,6,6,-1,-1,6,1,-6,-1,-1,6,-1]
private theorem k166_12 : ClosedSkeleton12 w166_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_13 : List Int := [-1,-1,6,6,-1,6,1,-6,-1,-1,6,-1]
private theorem k166_13 : ClosedSkeleton12 w166_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_14 : List Int := [1,6,6,1,1,6,1,-6,-1,-1,6,-1]
private theorem k166_14 : ClosedSkeleton12 w166_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_15 : List Int := [-1,-1,6,6,1,6,1,-6,-1,-1,6,-1]
private theorem k166_15 : ClosedSkeleton12 w166_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w166_16 : List Int := [6,1,6,-1,6,6,1,-6,-1,-1,6,-1]
private theorem k166_16 : ClosedSkeleton12 w166_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w166_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w166_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w166_16 28 (by decide +kernel))
def bucket166 : List (List Int) := [w166_0,w166_1,w166_2,w166_3,w166_4,w166_5,w166_6,w166_7,w166_8,w166_9,w166_10,w166_11,w166_12,w166_13,w166_14,w166_15,w166_16]
private theorem cov166 : dfaShardWords suffix166 6 = bucket166 := by decide +kernel
theorem close166 (v : List Int) (hv : v ∈ dfaShardWords suffix166 6) : ClosedSkeleton12 v := by
  rw [cov166] at hv
  simp only [bucket166,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k166_0
  · exact hv.symm ▸ k166_1
  · exact hv.symm ▸ k166_2
  · exact hv.symm ▸ k166_3
  · exact hv.symm ▸ k166_4
  · exact hv.symm ▸ k166_5
  · exact hv.symm ▸ k166_6
  · exact hv.symm ▸ k166_7
  · exact hv.symm ▸ k166_8
  · exact hv.symm ▸ k166_9
  · exact hv.symm ▸ k166_10
  · exact hv.symm ▸ k166_11
  · exact hv.symm ▸ k166_12
  · exact hv.symm ▸ k166_13
  · exact hv.symm ▸ k166_14
  · exact hv.symm ▸ k166_15
  · exact hv.symm ▸ k166_16
#print axioms close166
end AK3.Cost13.Batch
