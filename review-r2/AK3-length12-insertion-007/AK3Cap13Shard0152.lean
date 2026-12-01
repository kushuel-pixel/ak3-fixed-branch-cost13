import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix152 : List Int := [6,6,1,-6,-6,-1]
private def w152_0 : List Int := [-6,-1,6,-1,-1,-1,6,6,1,-6,-6,-1]
private theorem k152_0 : ClosedSkeleton12 w152_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_1 : List Int := [1,-6,-6,-6,-1,-1,6,6,1,-6,-6,-1]
private theorem k152_1 : ClosedSkeleton12 w152_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_2 : List Int := [1,6,6,6,-1,-1,6,6,1,-6,-6,-1]
private theorem k152_2 : ClosedSkeleton12 w152_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_3 : List Int := [6,-1,-1,-1,-6,-1,6,6,1,-6,-6,-1]
private theorem k152_3 : ClosedSkeleton12 w152_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w152_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 28 (by decide +kernel))
private def w152_4 : List Int := [6,1,1,1,-6,-1,6,6,1,-6,-6,-1]
private theorem k152_4 : ClosedSkeleton12 w152_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_5 : List Int := [-1,-6,1,-6,-6,-1,6,6,1,-6,-6,-1]
private theorem k152_5 : ClosedSkeleton12 w152_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w152_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 28 (by decide +kernel))
private def w152_6 : List Int := [-6,-1,-1,-1,6,-1,6,6,1,-6,-6,-1]
private theorem k152_6 : ClosedSkeleton12 w152_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_7 : List Int := [-6,1,1,1,6,-1,6,6,1,-6,-6,-1]
private theorem k152_7 : ClosedSkeleton12 w152_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_8 : List Int := [1,1,-6,1,6,-1,6,6,1,-6,-6,-1]
private theorem k152_8 : ClosedSkeleton12 w152_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w152_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w152_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_8 28 (by decide +kernel))
private def w152_9 : List Int := [-6,-1,6,1,1,1,6,6,1,-6,-6,-1]
private theorem k152_9 : ClosedSkeleton12 w152_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_10 : List Int := [1,-6,-1,-6,-6,1,6,6,1,-6,-6,-1]
private theorem k152_10 : ClosedSkeleton12 w152_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_11 : List Int := [1,-6,1,-6,-6,1,6,6,1,-6,-6,-1]
private theorem k152_11 : ClosedSkeleton12 w152_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_12 : List Int := [-1,-1,-6,-1,6,1,6,6,1,-6,-6,-1]
private theorem k152_12 : ClosedSkeleton12 w152_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_13 : List Int := [-1,-1,-6,1,6,1,6,6,1,-6,-6,-1]
private theorem k152_13 : ClosedSkeleton12 w152_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_14 : List Int := [-6,-6,-6,-6,-1,6,6,6,1,-6,-6,-1]
private theorem k152_14 : ClosedSkeleton12 w152_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket152 : List (List Int) := [w152_0,w152_1,w152_2,w152_3,w152_4,w152_5,w152_6,w152_7,w152_8,w152_9,w152_10,w152_11,w152_12,w152_13,w152_14]
private theorem cov152 : dfaShardWords suffix152 6 = bucket152 := by decide +kernel
theorem close152 (v : List Int) (hv : v ∈ dfaShardWords suffix152 6) : ClosedSkeleton12 v := by
  rw [cov152] at hv
  simp only [bucket152,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k152_0
  · exact hv.symm ▸ k152_1
  · exact hv.symm ▸ k152_2
  · exact hv.symm ▸ k152_3
  · exact hv.symm ▸ k152_4
  · exact hv.symm ▸ k152_5
  · exact hv.symm ▸ k152_6
  · exact hv.symm ▸ k152_7
  · exact hv.symm ▸ k152_8
  · exact hv.symm ▸ k152_9
  · exact hv.symm ▸ k152_10
  · exact hv.symm ▸ k152_11
  · exact hv.symm ▸ k152_12
  · exact hv.symm ▸ k152_13
  · exact hv.symm ▸ k152_14
#print axioms close152
end AK3.Cost13.Batch
