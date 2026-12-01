import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix587 : List Int := [6,-1,6,1,1,-6]
private def w587_0 : List Int := [1,6,1,6,-1,-1,6,-1,6,1,1,-6]
private theorem k587_0 : ClosedSkeleton12 w587_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w587_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_0 28 (by decide +kernel))
private def w587_1 : List Int := [6,1,6,6,-1,-1,6,-1,6,1,1,-6]
private theorem k587_1 : ClosedSkeleton12 w587_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_2 : List Int := [6,6,-1,-1,-6,-1,6,-1,6,1,1,-6]
private theorem k587_2 : ClosedSkeleton12 w587_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_3 : List Int := [-1,6,6,-1,-6,-1,6,-1,6,1,1,-6]
private theorem k587_3 : ClosedSkeleton12 w587_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_4 : List Int := [-6,-1,-1,6,6,-1,6,-1,6,1,1,-6]
private theorem k587_4 : ClosedSkeleton12 w587_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_4 28 (by decide +kernel))
private def w587_5 : List Int := [-1,-6,-1,-6,1,1,6,-1,6,1,1,-6]
private theorem k587_5 : ClosedSkeleton12 w587_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_6 : List Int := [-6,1,6,6,1,1,6,-1,6,1,1,-6]
private theorem k587_6 : ClosedSkeleton12 w587_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_7 : List Int := [-6,-6,-1,-1,-6,1,6,-1,6,1,1,-6]
private theorem k587_7 : ClosedSkeleton12 w587_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 28 (by decide +kernel))
private def w587_8 : List Int := [1,-6,-6,1,6,1,6,-1,6,1,1,-6]
private theorem k587_8 : ClosedSkeleton12 w587_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_9 : List Int := [6,-1,-1,6,6,1,6,-1,6,1,1,-6]
private theorem k587_9 : ClosedSkeleton12 w587_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_10 : List Int := [6,1,6,-1,-1,6,6,-1,6,1,1,-6]
private theorem k587_10 : ClosedSkeleton12 w587_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_10 28 (by decide +kernel))
private def w587_11 : List Int := [-6,-6,1,6,1,6,6,-1,6,1,1,-6]
private theorem k587_11 : ClosedSkeleton12 w587_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_12 : List Int := [1,1,6,-1,6,6,6,-1,6,1,1,-6]
private theorem k587_12 : ClosedSkeleton12 w587_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket587 : List (List Int) := [w587_0,w587_1,w587_2,w587_3,w587_4,w587_5,w587_6,w587_7,w587_8,w587_9,w587_10,w587_11,w587_12]
private theorem cov587 : dfaShardWords suffix587 6 = bucket587 := by decide +kernel
theorem close587 (v : List Int) (hv : v ∈ dfaShardWords suffix587 6) : ClosedSkeleton12 v := by
  rw [cov587] at hv
  simp only [bucket587,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k587_0
  · exact hv.symm ▸ k587_1
  · exact hv.symm ▸ k587_2
  · exact hv.symm ▸ k587_3
  · exact hv.symm ▸ k587_4
  · exact hv.symm ▸ k587_5
  · exact hv.symm ▸ k587_6
  · exact hv.symm ▸ k587_7
  · exact hv.symm ▸ k587_8
  · exact hv.symm ▸ k587_9
  · exact hv.symm ▸ k587_10
  · exact hv.symm ▸ k587_11
  · exact hv.symm ▸ k587_12
#print axioms close587
end AK3.Cost13.Batch
