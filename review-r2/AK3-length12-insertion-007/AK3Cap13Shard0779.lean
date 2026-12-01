import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix779 : List Int := [6,1,-6,-6,-1,6]
private def w779_0 : List Int := [6,-1,-6,-1,-1,-1,6,1,-6,-6,-1,6]
private theorem k779_0 : ClosedSkeleton12 w779_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_1 : List Int := [6,-1,6,-1,-1,-1,6,1,-6,-6,-1,6]
private theorem k779_1 : ClosedSkeleton12 w779_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_1 28 (by decide +kernel))
private def w779_2 : List Int := [-6,-1,-1,-1,-6,-1,6,1,-6,-6,-1,6]
private theorem k779_2 : ClosedSkeleton12 w779_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_2 28 (by decide +kernel))
private def w779_3 : List Int := [-6,1,1,1,-6,-1,6,1,-6,-6,-1,6]
private theorem k779_3 : ClosedSkeleton12 w779_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_4 : List Int := [1,1,-6,1,-6,-1,6,1,-6,-6,-1,6]
private theorem k779_4 : ClosedSkeleton12 w779_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_5 : List Int := [-1,-6,1,6,6,-1,6,1,-6,-6,-1,6]
private theorem k779_5 : ClosedSkeleton12 w779_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_6 : List Int := [6,-1,-6,1,1,1,6,1,-6,-6,-1,6]
private theorem k779_6 : ClosedSkeleton12 w779_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_6 28 (by decide +kernel))
private def w779_7 : List Int := [6,-1,6,1,1,1,6,1,-6,-6,-1,6]
private theorem k779_7 : ClosedSkeleton12 w779_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_8 : List Int := [-1,-1,-1,6,1,1,6,1,-6,-6,-1,6]
private theorem k779_8 : ClosedSkeleton12 w779_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_9 : List Int := [1,1,1,6,1,1,6,1,-6,-6,-1,6]
private theorem k779_9 : ClosedSkeleton12 w779_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_10 : List Int := [-1,-1,6,1,-6,1,6,1,-6,-6,-1,6]
private theorem k779_10 : ClosedSkeleton12 w779_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_11 : List Int := [6,1,-6,-6,-6,1,6,1,-6,-6,-1,6]
private theorem k779_11 : ClosedSkeleton12 w779_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_12 : List Int := [1,6,1,6,6,1,6,1,-6,-6,-1,6]
private theorem k779_12 : ClosedSkeleton12 w779_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_12 28 (by decide +kernel))
private def w779_13 : List Int := [6,1,6,6,6,1,6,1,-6,-6,-1,6]
private theorem k779_13 : ClosedSkeleton12 w779_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_14 : List Int := [6,6,6,6,-1,6,6,1,-6,-6,-1,6]
private theorem k779_14 : ClosedSkeleton12 w779_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w779_15 : List Int := [-6,-6,-1,6,6,6,6,1,-6,-6,-1,6]
private theorem k779_15 : ClosedSkeleton12 w779_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w779_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w779_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w779_15 28 (by decide +kernel))
def bucket779 : List (List Int) := [w779_0,w779_1,w779_2,w779_3,w779_4,w779_5,w779_6,w779_7,w779_8,w779_9,w779_10,w779_11,w779_12,w779_13,w779_14,w779_15]
private theorem cov779 : dfaShardWords suffix779 6 = bucket779 := by decide +kernel
theorem close779 (v : List Int) (hv : v ∈ dfaShardWords suffix779 6) : ClosedSkeleton12 v := by
  rw [cov779] at hv
  simp only [bucket779,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k779_0
  · exact hv.symm ▸ k779_1
  · exact hv.symm ▸ k779_2
  · exact hv.symm ▸ k779_3
  · exact hv.symm ▸ k779_4
  · exact hv.symm ▸ k779_5
  · exact hv.symm ▸ k779_6
  · exact hv.symm ▸ k779_7
  · exact hv.symm ▸ k779_8
  · exact hv.symm ▸ k779_9
  · exact hv.symm ▸ k779_10
  · exact hv.symm ▸ k779_11
  · exact hv.symm ▸ k779_12
  · exact hv.symm ▸ k779_13
  · exact hv.symm ▸ k779_14
  · exact hv.symm ▸ k779_15
#print axioms close779
end AK3.Cost13.Batch
