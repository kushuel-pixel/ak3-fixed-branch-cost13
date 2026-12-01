import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix853 : List Int := [1,6,1,-6,1,6]
private def w853_0 : List Int := [-1,-6,1,1,1,1,1,6,1,-6,1,6]
private theorem k853_0 : ClosedSkeleton12 w853_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_1 : List Int := [-6,-6,-6,-1,-6,1,1,6,1,-6,1,6]
private theorem k853_1 : ClosedSkeleton12 w853_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_1 28 (by decide +kernel))
private def w853_2 : List Int := [6,6,6,-1,-6,1,1,6,1,-6,1,6]
private theorem k853_2 : ClosedSkeleton12 w853_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_2 28 (by decide +kernel))
private def w853_3 : List Int := [-6,-1,-6,-6,-6,1,1,6,1,-6,1,6]
private theorem k853_3 : ClosedSkeleton12 w853_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_4 : List Int := [-6,-1,6,6,6,1,1,6,1,-6,1,6]
private theorem k853_4 : ClosedSkeleton12 w853_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_5 : List Int := [-6,1,1,6,1,-6,1,6,1,-6,1,6]
private theorem k853_5 : ClosedSkeleton12 w853_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_5 28 (by decide +kernel))
private def w853_6 : List Int := [6,-1,-6,1,-6,-6,1,6,1,-6,1,6]
private theorem k853_6 : ClosedSkeleton12 w853_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 28 (by decide +kernel))
private def w853_7 : List Int := [6,-1,6,1,-6,-6,1,6,1,-6,1,6]
private theorem k853_7 : ClosedSkeleton12 w853_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_8 : List Int := [-6,-6,-1,-1,-1,6,1,6,1,-6,1,6]
private theorem k853_8 : ClosedSkeleton12 w853_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_8 28 (by decide +kernel))
private def w853_9 : List Int := [-6,-6,1,1,1,6,1,6,1,-6,1,6]
private theorem k853_9 : ClosedSkeleton12 w853_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_10 : List Int := [6,1,1,-6,1,6,1,6,1,-6,1,6]
private theorem k853_10 : ClosedSkeleton12 w853_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_11 : List Int := [6,1,1,6,1,6,1,6,1,-6,1,6]
private theorem k853_11 : ClosedSkeleton12 w853_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_11 28 (by decide +kernel))
private def w853_12 : List Int := [-6,-1,6,1,6,6,1,6,1,-6,1,6]
private theorem k853_12 : ClosedSkeleton12 w853_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket853 : List (List Int) := [w853_0,w853_1,w853_2,w853_3,w853_4,w853_5,w853_6,w853_7,w853_8,w853_9,w853_10,w853_11,w853_12]
private theorem cov853 : dfaShardWords suffix853 6 = bucket853 := by decide +kernel
theorem close853 (v : List Int) (hv : v ∈ dfaShardWords suffix853 6) : ClosedSkeleton12 v := by
  rw [cov853] at hv
  simp only [bucket853,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k853_0
  · exact hv.symm ▸ k853_1
  · exact hv.symm ▸ k853_2
  · exact hv.symm ▸ k853_3
  · exact hv.symm ▸ k853_4
  · exact hv.symm ▸ k853_5
  · exact hv.symm ▸ k853_6
  · exact hv.symm ▸ k853_7
  · exact hv.symm ▸ k853_8
  · exact hv.symm ▸ k853_9
  · exact hv.symm ▸ k853_10
  · exact hv.symm ▸ k853_11
  · exact hv.symm ▸ k853_12
#print axioms close853
end AK3.Cost13.Batch
