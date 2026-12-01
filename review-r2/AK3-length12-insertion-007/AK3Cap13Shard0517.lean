import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix517 : List Int := [1,-6,-1,-6,-1,-6]
private def w517_0 : List Int := [1,6,1,1,1,1,1,-6,-1,-6,-1,-6]
private theorem k517_0 : ClosedSkeleton12 w517_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w517_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_0 28 (by decide +kernel))
private def w517_1 : List Int := [6,1,6,1,1,1,1,-6,-1,-6,-1,-6]
private theorem k517_1 : ClosedSkeleton12 w517_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_2 : List Int := [-1,-1,-6,-1,-6,1,1,-6,-1,-6,-1,-6]
private theorem k517_2 : ClosedSkeleton12 w517_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_3 : List Int := [-1,-1,-6,1,-6,1,1,-6,-1,-6,-1,-6]
private theorem k517_3 : ClosedSkeleton12 w517_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_4 : List Int := [-6,-6,-6,1,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_4 : ClosedSkeleton12 w517_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_5 : List Int := [6,6,6,1,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_5 : ClosedSkeleton12 w517_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_5 28 (by decide +kernel))
private def w517_6 : List Int := [1,-6,-1,6,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_6 : ClosedSkeleton12 w517_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 28 (by decide +kernel))
private def w517_7 : List Int := [1,-6,1,6,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_7 : ClosedSkeleton12 w517_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_7 28 (by decide +kernel))
private def w517_8 : List Int := [-6,-1,-1,-6,1,-6,1,-6,-1,-6,-1,-6]
private theorem k517_8 : ClosedSkeleton12 w517_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_9 : List Int := [6,-1,-6,-1,-6,-6,1,-6,-1,-6,-1,-6]
private theorem k517_9 : ClosedSkeleton12 w517_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_10 : List Int := [6,-1,6,-1,-6,-6,1,-6,-1,-6,-1,-6]
private theorem k517_10 : ClosedSkeleton12 w517_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_11 : List Int := [6,1,1,-6,-1,6,1,-6,-1,-6,-1,-6]
private theorem k517_11 : ClosedSkeleton12 w517_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_12 : List Int := [6,1,1,6,-1,6,1,-6,-1,-6,-1,-6]
private theorem k517_12 : ClosedSkeleton12 w517_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_12 28 (by decide +kernel))
private def w517_13 : List Int := [6,6,6,6,1,6,1,-6,-1,-6,-1,-6]
private theorem k517_13 : ClosedSkeleton12 w517_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_14 : List Int := [-6,1,-6,1,6,6,1,-6,-1,-6,-1,-6]
private theorem k517_14 : ClosedSkeleton12 w517_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket517 : List (List Int) := [w517_0,w517_1,w517_2,w517_3,w517_4,w517_5,w517_6,w517_7,w517_8,w517_9,w517_10,w517_11,w517_12,w517_13,w517_14]
private theorem cov517 : dfaShardWords suffix517 6 = bucket517 := by decide +kernel
theorem close517 (v : List Int) (hv : v ∈ dfaShardWords suffix517 6) : ClosedSkeleton12 v := by
  rw [cov517] at hv
  simp only [bucket517,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k517_0
  · exact hv.symm ▸ k517_1
  · exact hv.symm ▸ k517_2
  · exact hv.symm ▸ k517_3
  · exact hv.symm ▸ k517_4
  · exact hv.symm ▸ k517_5
  · exact hv.symm ▸ k517_6
  · exact hv.symm ▸ k517_7
  · exact hv.symm ▸ k517_8
  · exact hv.symm ▸ k517_9
  · exact hv.symm ▸ k517_10
  · exact hv.symm ▸ k517_11
  · exact hv.symm ▸ k517_12
  · exact hv.symm ▸ k517_13
  · exact hv.symm ▸ k517_14
#print axioms close517
end AK3.Cost13.Batch
