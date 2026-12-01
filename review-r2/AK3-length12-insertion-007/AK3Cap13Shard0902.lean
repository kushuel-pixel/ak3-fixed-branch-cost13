import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix902 : List Int := [6,-1,-6,-1,6,6]
private def w902_0 : List Int := [6,-1,-1,-6,-1,-1,6,-1,-6,-1,6,6]
private theorem k902_0 : ClosedSkeleton12 w902_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_1 : List Int := [-1,-6,1,1,-6,-1,6,-1,-6,-1,6,6]
private theorem k902_1 : ClosedSkeleton12 w902_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_2 : List Int := [-6,1,6,-1,6,-1,6,-1,-6,-1,6,6]
private theorem k902_2 : ClosedSkeleton12 w902_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_3 : List Int := [-6,1,6,1,6,-1,6,-1,-6,-1,6,6]
private theorem k902_3 : ClosedSkeleton12 w902_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_3 28 (by decide +kernel))
private def w902_4 : List Int := [6,6,1,6,6,-1,6,-1,-6,-1,6,6]
private theorem k902_4 : ClosedSkeleton12 w902_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_5 : List Int := [-6,-1,-1,-6,1,1,6,-1,-6,-1,6,6]
private theorem k902_5 : ClosedSkeleton12 w902_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_6 : List Int := [6,-1,-6,-1,-6,1,6,-1,-6,-1,6,6]
private theorem k902_6 : ClosedSkeleton12 w902_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_7 : List Int := [6,-1,6,-1,-6,1,6,-1,-6,-1,6,6]
private theorem k902_7 : ClosedSkeleton12 w902_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 28 (by decide +kernel))
private def w902_8 : List Int := [1,6,-1,-1,6,1,6,-1,-6,-1,6,6]
private theorem k902_8 : ClosedSkeleton12 w902_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_8 28 (by decide +kernel))
private def w902_9 : List Int := [-6,-6,1,6,6,1,6,-1,-6,-1,6,6]
private theorem k902_9 : ClosedSkeleton12 w902_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_9 28 (by decide +kernel))
private def w902_10 : List Int := [1,-6,-1,-6,-1,6,6,-1,-6,-1,6,6]
private theorem k902_10 : ClosedSkeleton12 w902_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_11 : List Int := [1,-6,1,-6,-1,6,6,-1,-6,-1,6,6]
private theorem k902_11 : ClosedSkeleton12 w902_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_12 : List Int := [-1,-1,6,1,1,6,6,-1,-6,-1,6,6]
private theorem k902_12 : ClosedSkeleton12 w902_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 28 (by decide +kernel))
private def w902_13 : List Int := [6,1,-6,-6,1,6,6,-1,-6,-1,6,6]
private theorem k902_13 : ClosedSkeleton12 w902_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_14 : List Int := [-1,-6,-6,-1,6,6,6,-1,-6,-1,6,6]
private theorem k902_14 : ClosedSkeleton12 w902_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_14 28 (by decide +kernel))
def bucket902 : List (List Int) := [w902_0,w902_1,w902_2,w902_3,w902_4,w902_5,w902_6,w902_7,w902_8,w902_9,w902_10,w902_11,w902_12,w902_13,w902_14]
private theorem cov902 : dfaShardWords suffix902 6 = bucket902 := by decide +kernel
theorem close902 (v : List Int) (hv : v ∈ dfaShardWords suffix902 6) : ClosedSkeleton12 v := by
  rw [cov902] at hv
  simp only [bucket902,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k902_0
  · exact hv.symm ▸ k902_1
  · exact hv.symm ▸ k902_2
  · exact hv.symm ▸ k902_3
  · exact hv.symm ▸ k902_4
  · exact hv.symm ▸ k902_5
  · exact hv.symm ▸ k902_6
  · exact hv.symm ▸ k902_7
  · exact hv.symm ▸ k902_8
  · exact hv.symm ▸ k902_9
  · exact hv.symm ▸ k902_10
  · exact hv.symm ▸ k902_11
  · exact hv.symm ▸ k902_12
  · exact hv.symm ▸ k902_13
  · exact hv.symm ▸ k902_14
#print axioms close902
end AK3.Cost13.Batch
