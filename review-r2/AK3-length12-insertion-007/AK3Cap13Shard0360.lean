import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix360 : List Int := [-1,-1,-6,1,-6,1]
private def w360_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,-1,-6,1,-6,1]
private theorem k360_0 : ClosedSkeleton12 w360_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,-1,-6,1,-6,1]
private theorem k360_1 : ClosedSkeleton12 w360_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_2 : List Int := [-1,6,1,1,-6,-1,-1,-1,-6,1,-6,1]
private theorem k360_2 : ClosedSkeleton12 w360_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_3 : List Int := [1,6,1,1,6,-1,-1,-1,-6,1,-6,1]
private theorem k360_3 : ClosedSkeleton12 w360_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_4 : List Int := [6,1,6,1,6,-1,-1,-1,-6,1,-6,1]
private theorem k360_4 : ClosedSkeleton12 w360_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_5 : List Int := [6,-1,-6,-6,-1,-6,-1,-1,-6,1,-6,1]
private theorem k360_5 : ClosedSkeleton12 w360_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w360_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_5 28 (by decide +kernel))
private def w360_6 : List Int := [6,-1,6,6,-1,-6,-1,-1,-6,1,-6,1]
private theorem k360_6 : ClosedSkeleton12 w360_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_6 28 (by decide +kernel))
private def w360_7 : List Int := [6,1,1,1,1,-6,-1,-1,-6,1,-6,1]
private theorem k360_7 : ClosedSkeleton12 w360_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_7 28 (by decide +kernel))
private def w360_8 : List Int := [-1,-6,1,-6,1,-6,-1,-1,-6,1,-6,1]
private theorem k360_8 : ClosedSkeleton12 w360_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_9 : List Int := [1,-6,-6,1,-6,-6,-1,-1,-6,1,-6,1]
private theorem k360_9 : ClosedSkeleton12 w360_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_10 : List Int := [-1,-1,6,-1,-1,6,-1,-1,-6,1,-6,1]
private theorem k360_10 : ClosedSkeleton12 w360_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_11 : List Int := [-1,6,-1,6,-1,6,-1,-1,-6,1,-6,1]
private theorem k360_11 : ClosedSkeleton12 w360_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_12 : List Int := [1,-6,-1,-6,1,6,-1,-1,-6,1,-6,1]
private theorem k360_12 : ClosedSkeleton12 w360_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w360_13 : List Int := [1,-6,1,-6,1,6,-1,-1,-6,1,-6,1]
private theorem k360_13 : ClosedSkeleton12 w360_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w360_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w360_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w360_13 28 (by decide +kernel))
private def w360_14 : List Int := [-6,-6,-1,-1,6,6,-1,-1,-6,1,-6,1]
private theorem k360_14 : ClosedSkeleton12 w360_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket360 : List (List Int) := [w360_0,w360_1,w360_2,w360_3,w360_4,w360_5,w360_6,w360_7,w360_8,w360_9,w360_10,w360_11,w360_12,w360_13,w360_14]
private theorem cov360 : dfaShardWords suffix360 6 = bucket360 := by decide +kernel
theorem close360 (v : List Int) (hv : v ∈ dfaShardWords suffix360 6) : ClosedSkeleton12 v := by
  rw [cov360] at hv
  simp only [bucket360,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k360_0
  · exact hv.symm ▸ k360_1
  · exact hv.symm ▸ k360_2
  · exact hv.symm ▸ k360_3
  · exact hv.symm ▸ k360_4
  · exact hv.symm ▸ k360_5
  · exact hv.symm ▸ k360_6
  · exact hv.symm ▸ k360_7
  · exact hv.symm ▸ k360_8
  · exact hv.symm ▸ k360_9
  · exact hv.symm ▸ k360_10
  · exact hv.symm ▸ k360_11
  · exact hv.symm ▸ k360_12
  · exact hv.symm ▸ k360_13
  · exact hv.symm ▸ k360_14
#print axioms close360
end AK3.Cost13.Batch
