import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix230 : List Int := [-6,-6,1,6,6,-1]
private def w230_0 : List Int := [6,-1,-6,-1,-1,-1,-6,-6,1,6,6,-1]
private theorem k230_0 : ClosedSkeleton12 w230_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_1 : List Int := [6,-1,6,-1,-1,-1,-6,-6,1,6,6,-1]
private theorem k230_1 : ClosedSkeleton12 w230_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w230_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 28 (by decide +kernel))
private def w230_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,-6,1,6,6,-1]
private theorem k230_2 : ClosedSkeleton12 w230_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_3 : List Int := [-6,1,1,1,-6,-1,-6,-6,1,6,6,-1]
private theorem k230_3 : ClosedSkeleton12 w230_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_4 : List Int := [1,1,-6,1,-6,-1,-6,-6,1,6,6,-1]
private theorem k230_4 : ClosedSkeleton12 w230_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_5 : List Int := [-1,-6,1,6,6,-1,-6,-6,1,6,6,-1]
private theorem k230_5 : ClosedSkeleton12 w230_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_6 : List Int := [6,-1,-6,1,1,1,-6,-6,1,6,6,-1]
private theorem k230_6 : ClosedSkeleton12 w230_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_6 28 (by decide +kernel))
private def w230_7 : List Int := [6,-1,6,1,1,1,-6,-6,1,6,6,-1]
private theorem k230_7 : ClosedSkeleton12 w230_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_8 : List Int := [-1,-1,-1,6,1,1,-6,-6,1,6,6,-1]
private theorem k230_8 : ClosedSkeleton12 w230_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_9 : List Int := [1,1,1,6,1,1,-6,-6,1,6,6,-1]
private theorem k230_9 : ClosedSkeleton12 w230_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_10 : List Int := [-1,-1,6,1,-6,1,-6,-6,1,6,6,-1]
private theorem k230_10 : ClosedSkeleton12 w230_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_11 : List Int := [6,1,-6,-6,-6,1,-6,-6,1,6,6,-1]
private theorem k230_11 : ClosedSkeleton12 w230_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_12 : List Int := [1,6,1,6,6,1,-6,-6,1,6,6,-1]
private theorem k230_12 : ClosedSkeleton12 w230_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_13 : List Int := [6,1,6,6,6,1,-6,-6,1,6,6,-1]
private theorem k230_13 : ClosedSkeleton12 w230_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_14 : List Int := [6,6,6,6,-1,-6,-6,-6,1,6,6,-1]
private theorem k230_14 : ClosedSkeleton12 w230_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,-6,1,6,6,-1]
private theorem k230_15 : ClosedSkeleton12 w230_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w230_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 28 (by decide +kernel))
def bucket230 : List (List Int) := [w230_0,w230_1,w230_2,w230_3,w230_4,w230_5,w230_6,w230_7,w230_8,w230_9,w230_10,w230_11,w230_12,w230_13,w230_14,w230_15]
private theorem cov230 : dfaShardWords suffix230 6 = bucket230 := by decide +kernel
theorem close230 (v : List Int) (hv : v ∈ dfaShardWords suffix230 6) : ClosedSkeleton12 v := by
  rw [cov230] at hv
  simp only [bucket230,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k230_0
  · exact hv.symm ▸ k230_1
  · exact hv.symm ▸ k230_2
  · exact hv.symm ▸ k230_3
  · exact hv.symm ▸ k230_4
  · exact hv.symm ▸ k230_5
  · exact hv.symm ▸ k230_6
  · exact hv.symm ▸ k230_7
  · exact hv.symm ▸ k230_8
  · exact hv.symm ▸ k230_9
  · exact hv.symm ▸ k230_10
  · exact hv.symm ▸ k230_11
  · exact hv.symm ▸ k230_12
  · exact hv.symm ▸ k230_13
  · exact hv.symm ▸ k230_14
  · exact hv.symm ▸ k230_15
#print axioms close230
end AK3.Cost13.Batch
