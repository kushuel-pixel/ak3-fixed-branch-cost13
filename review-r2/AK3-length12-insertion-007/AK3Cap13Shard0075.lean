import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix75 : List Int := [1,1,6,6,-1,-1]
private def w75_0 : List Int := [1,6,1,1,1,1,1,1,6,6,-1,-1]
private theorem k75_0 : ClosedSkeleton12 w75_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_1 : List Int := [6,1,6,1,1,1,1,1,6,6,-1,-1]
private theorem k75_1 : ClosedSkeleton12 w75_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_1 28 (by decide +kernel))
private def w75_2 : List Int := [-1,-1,-6,-1,-6,1,1,1,6,6,-1,-1]
private theorem k75_2 : ClosedSkeleton12 w75_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_3 : List Int := [-1,-1,-6,1,-6,1,1,1,6,6,-1,-1]
private theorem k75_3 : ClosedSkeleton12 w75_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_4 : List Int := [-6,-6,-6,1,6,1,1,1,6,6,-1,-1]
private theorem k75_4 : ClosedSkeleton12 w75_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_5 : List Int := [6,6,6,1,6,1,1,1,6,6,-1,-1]
private theorem k75_5 : ClosedSkeleton12 w75_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_6 : List Int := [1,-6,-1,6,6,1,1,1,6,6,-1,-1]
private theorem k75_6 : ClosedSkeleton12 w75_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_7 : List Int := [1,-6,1,6,6,1,1,1,6,6,-1,-1]
private theorem k75_7 : ClosedSkeleton12 w75_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_8 : List Int := [-6,-1,-1,-6,1,-6,1,1,6,6,-1,-1]
private theorem k75_8 : ClosedSkeleton12 w75_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_8 28 (by decide +kernel))
private def w75_9 : List Int := [6,-1,-6,-1,-6,-6,1,1,6,6,-1,-1]
private theorem k75_9 : ClosedSkeleton12 w75_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_10 : List Int := [6,-1,6,-1,-6,-6,1,1,6,6,-1,-1]
private theorem k75_10 : ClosedSkeleton12 w75_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_10 28 (by decide +kernel))
private def w75_11 : List Int := [6,1,1,-6,-1,6,1,1,6,6,-1,-1]
private theorem k75_11 : ClosedSkeleton12 w75_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_11 28 (by decide +kernel))
private def w75_12 : List Int := [6,1,1,6,-1,6,1,1,6,6,-1,-1]
private theorem k75_12 : ClosedSkeleton12 w75_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_12 28 (by decide +kernel))
private def w75_13 : List Int := [6,6,6,6,1,6,1,1,6,6,-1,-1]
private theorem k75_13 : ClosedSkeleton12 w75_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_14 : List Int := [-6,1,-6,1,6,6,1,1,6,6,-1,-1]
private theorem k75_14 : ClosedSkeleton12 w75_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_14 28 (by decide +kernel))
def bucket75 : List (List Int) := [w75_0,w75_1,w75_2,w75_3,w75_4,w75_5,w75_6,w75_7,w75_8,w75_9,w75_10,w75_11,w75_12,w75_13,w75_14]
private theorem cov75 : dfaShardWords suffix75 6 = bucket75 := by decide +kernel
theorem close75 (v : List Int) (hv : v ∈ dfaShardWords suffix75 6) : ClosedSkeleton12 v := by
  rw [cov75] at hv
  simp only [bucket75,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k75_0
  · exact hv.symm ▸ k75_1
  · exact hv.symm ▸ k75_2
  · exact hv.symm ▸ k75_3
  · exact hv.symm ▸ k75_4
  · exact hv.symm ▸ k75_5
  · exact hv.symm ▸ k75_6
  · exact hv.symm ▸ k75_7
  · exact hv.symm ▸ k75_8
  · exact hv.symm ▸ k75_9
  · exact hv.symm ▸ k75_10
  · exact hv.symm ▸ k75_11
  · exact hv.symm ▸ k75_12
  · exact hv.symm ▸ k75_13
  · exact hv.symm ▸ k75_14
#print axioms close75
end AK3.Cost13.Batch
