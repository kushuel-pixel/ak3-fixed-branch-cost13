import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix563 : List Int := [6,1,6,6,-1,-6]
private def w563_0 : List Int := [-6,-1,6,-1,-1,-1,6,1,6,6,-1,-6]
private theorem k563_0 : ClosedSkeleton12 w563_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w563_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_0 28 (by decide +kernel))
private def w563_1 : List Int := [1,-6,-6,-6,-1,-1,6,1,6,6,-1,-6]
private theorem k563_1 : ClosedSkeleton12 w563_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_2 : List Int := [1,6,6,6,-1,-1,6,1,6,6,-1,-6]
private theorem k563_2 : ClosedSkeleton12 w563_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_3 : List Int := [6,-1,-1,-1,-6,-1,6,1,6,6,-1,-6]
private theorem k563_3 : ClosedSkeleton12 w563_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_4 : List Int := [6,1,1,1,-6,-1,6,1,6,6,-1,-6]
private theorem k563_4 : ClosedSkeleton12 w563_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_5 : List Int := [-1,-6,1,-6,-6,-1,6,1,6,6,-1,-6]
private theorem k563_5 : ClosedSkeleton12 w563_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_6 : List Int := [-6,-1,-1,-1,6,-1,6,1,6,6,-1,-6]
private theorem k563_6 : ClosedSkeleton12 w563_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_7 : List Int := [-6,1,1,1,6,-1,6,1,6,6,-1,-6]
private theorem k563_7 : ClosedSkeleton12 w563_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w563_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_7 28 (by decide +kernel))
private def w563_8 : List Int := [1,1,-6,1,6,-1,6,1,6,6,-1,-6]
private theorem k563_8 : ClosedSkeleton12 w563_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w563_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_8 28 (by decide +kernel))
private def w563_9 : List Int := [-6,-1,6,1,1,1,6,1,6,6,-1,-6]
private theorem k563_9 : ClosedSkeleton12 w563_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_10 : List Int := [1,-6,-1,-6,-6,1,6,1,6,6,-1,-6]
private theorem k563_10 : ClosedSkeleton12 w563_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_11 : List Int := [1,-6,1,-6,-6,1,6,1,6,6,-1,-6]
private theorem k563_11 : ClosedSkeleton12 w563_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w563_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w563_11 28 (by decide +kernel))
private def w563_12 : List Int := [-1,-1,-6,-1,6,1,6,1,6,6,-1,-6]
private theorem k563_12 : ClosedSkeleton12 w563_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_13 : List Int := [-1,-1,-6,1,6,1,6,1,6,6,-1,-6]
private theorem k563_13 : ClosedSkeleton12 w563_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w563_14 : List Int := [-6,-6,-6,-6,-1,6,6,1,6,6,-1,-6]
private theorem k563_14 : ClosedSkeleton12 w563_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket563 : List (List Int) := [w563_0,w563_1,w563_2,w563_3,w563_4,w563_5,w563_6,w563_7,w563_8,w563_9,w563_10,w563_11,w563_12,w563_13,w563_14]
private theorem cov563 : dfaShardWords suffix563 6 = bucket563 := by decide +kernel
theorem close563 (v : List Int) (hv : v ∈ dfaShardWords suffix563 6) : ClosedSkeleton12 v := by
  rw [cov563] at hv
  simp only [bucket563,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k563_0
  · exact hv.symm ▸ k563_1
  · exact hv.symm ▸ k563_2
  · exact hv.symm ▸ k563_3
  · exact hv.symm ▸ k563_4
  · exact hv.symm ▸ k563_5
  · exact hv.symm ▸ k563_6
  · exact hv.symm ▸ k563_7
  · exact hv.symm ▸ k563_8
  · exact hv.symm ▸ k563_9
  · exact hv.symm ▸ k563_10
  · exact hv.symm ▸ k563_11
  · exact hv.symm ▸ k563_12
  · exact hv.symm ▸ k563_13
  · exact hv.symm ▸ k563_14
#print axioms close563
end AK3.Cost13.Batch
