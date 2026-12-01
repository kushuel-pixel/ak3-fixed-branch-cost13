import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix27 : List Int := [-1,-1,-1,-6,-1,-1]
private def w27_0 : List Int := [1,-6,-6,-1,-1,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_0 : ClosedSkeleton12 w27_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_0 28 (by decide +kernel))
private def w27_1 : List Int := [-6,1,-6,1,-6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_1 : ClosedSkeleton12 w27_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_2 : List Int := [-6,-6,1,-6,-6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_2 : ClosedSkeleton12 w27_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_3 : List Int := [6,-1,-6,-1,6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_3 : ClosedSkeleton12 w27_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_4 : List Int := [6,-1,6,-1,6,-1,-1,-1,-1,-6,-1,-1]
private theorem k27_4 : ClosedSkeleton12 w27_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,-1,-1,-6,-1,-1]
private theorem k27_5 : ClosedSkeleton12 w27_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_6 : List Int := [-1,-1,-6,1,1,-6,-1,-1,-1,-6,-1,-1]
private theorem k27_6 : ClosedSkeleton12 w27_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_7 : List Int := [1,1,1,1,-6,-6,-1,-1,-1,-6,-1,-1]
private theorem k27_7 : ClosedSkeleton12 w27_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_8 : List Int := [-6,-6,-6,-1,-1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_8 : ClosedSkeleton12 w27_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_9 : List Int := [6,6,6,-1,-1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_9 : ClosedSkeleton12 w27_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_10 : List Int := [-6,-1,-6,-6,-1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_10 : ClosedSkeleton12 w27_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_11 : List Int := [-1,-6,1,6,1,6,-1,-1,-1,-6,-1,-1]
private theorem k27_11 : ClosedSkeleton12 w27_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w27_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_11 28 (by decide +kernel))
private def w27_12 : List Int := [1,6,6,-1,6,6,-1,-1,-1,-6,-1,-1]
private theorem k27_12 : ClosedSkeleton12 w27_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_13 : List Int := [1,6,6,1,6,6,-1,-1,-1,-6,-1,-1]
private theorem k27_13 : ClosedSkeleton12 w27_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w27_14 : List Int := [-1,-1,6,6,6,6,-1,-1,-1,-6,-1,-1]
private theorem k27_14 : ClosedSkeleton12 w27_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w27_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w27_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w27_14 28 (by decide +kernel))
def bucket27 : List (List Int) := [w27_0,w27_1,w27_2,w27_3,w27_4,w27_5,w27_6,w27_7,w27_8,w27_9,w27_10,w27_11,w27_12,w27_13,w27_14]
private theorem cov27 : dfaShardWords suffix27 6 = bucket27 := by decide +kernel
theorem close27 (v : List Int) (hv : v ∈ dfaShardWords suffix27 6) : ClosedSkeleton12 v := by
  rw [cov27] at hv
  simp only [bucket27,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k27_0
  · exact hv.symm ▸ k27_1
  · exact hv.symm ▸ k27_2
  · exact hv.symm ▸ k27_3
  · exact hv.symm ▸ k27_4
  · exact hv.symm ▸ k27_5
  · exact hv.symm ▸ k27_6
  · exact hv.symm ▸ k27_7
  · exact hv.symm ▸ k27_8
  · exact hv.symm ▸ k27_9
  · exact hv.symm ▸ k27_10
  · exact hv.symm ▸ k27_11
  · exact hv.symm ▸ k27_12
  · exact hv.symm ▸ k27_13
  · exact hv.symm ▸ k27_14
#print axioms close27
end AK3.Cost13.Batch
