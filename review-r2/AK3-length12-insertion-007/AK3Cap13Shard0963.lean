import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix963 : List Int := [-1,-1,6,6,6,6]
private def w963_0 : List Int := [-1,-6,-1,-1,-1,-1,-1,-1,6,6,6,6]
private theorem k963_0 : ClosedSkeleton12 w963_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_0 28 (by decide +kernel))
private def w963_1 : List Int := [-1,-1,-1,-6,-1,-1,-1,-1,6,6,6,6]
private theorem k963_1 : ClosedSkeleton12 w963_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_1 28 (by decide +kernel))
private def w963_2 : List Int := [1,1,1,-6,-1,-1,-1,-1,6,6,6,6]
private theorem k963_2 : ClosedSkeleton12 w963_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_3 : List Int := [-6,-6,-6,-1,-6,-1,-1,-1,6,6,6,6]
private theorem k963_3 : ClosedSkeleton12 w963_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_4 : List Int := [6,6,6,-1,-6,-1,-1,-1,6,6,6,6]
private theorem k963_4 : ClosedSkeleton12 w963_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_5 : List Int := [-6,-1,-6,-6,-6,-1,-1,-1,6,6,6,6]
private theorem k963_5 : ClosedSkeleton12 w963_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_6 : List Int := [-6,-1,6,6,6,-1,-1,-1,6,6,6,6]
private theorem k963_6 : ClosedSkeleton12 w963_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_7 : List Int := [-6,-1,-1,6,-1,-6,-1,-1,6,6,6,6]
private theorem k963_7 : ClosedSkeleton12 w963_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_8 : List Int := [-6,-1,-1,6,1,-6,-1,-1,6,6,6,6]
private theorem k963_8 : ClosedSkeleton12 w963_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_8 28 (by decide +kernel))
private def w963_9 : List Int := [6,1,-6,-1,-6,-6,-1,-1,6,6,6,6]
private theorem k963_9 : ClosedSkeleton12 w963_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w963_9 28 (by decide +kernel))
private def w963_10 : List Int := [6,6,1,-6,-6,-6,-1,-1,6,6,6,6]
private theorem k963_10 : ClosedSkeleton12 w963_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_11 : List Int := [6,-1,-1,-6,-1,6,-1,-1,6,6,6,6]
private theorem k963_11 : ClosedSkeleton12 w963_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_12 : List Int := [-6,1,6,-1,6,6,-1,-1,6,6,6,6]
private theorem k963_12 : ClosedSkeleton12 w963_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w963_13 : List Int := [-6,1,6,1,6,6,-1,-1,6,6,6,6]
private theorem k963_13 : ClosedSkeleton12 w963_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w963_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w963_13 28 (by decide +kernel))
private def w963_14 : List Int := [6,6,1,6,6,6,-1,-1,6,6,6,6]
private theorem k963_14 : ClosedSkeleton12 w963_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket963 : List (List Int) := [w963_0,w963_1,w963_2,w963_3,w963_4,w963_5,w963_6,w963_7,w963_8,w963_9,w963_10,w963_11,w963_12,w963_13,w963_14]
private theorem cov963 : dfaShardWords suffix963 6 = bucket963 := by decide +kernel
theorem close963 (v : List Int) (hv : v ∈ dfaShardWords suffix963 6) : ClosedSkeleton12 v := by
  rw [cov963] at hv
  simp only [bucket963,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k963_0
  · exact hv.symm ▸ k963_1
  · exact hv.symm ▸ k963_2
  · exact hv.symm ▸ k963_3
  · exact hv.symm ▸ k963_4
  · exact hv.symm ▸ k963_5
  · exact hv.symm ▸ k963_6
  · exact hv.symm ▸ k963_7
  · exact hv.symm ▸ k963_8
  · exact hv.symm ▸ k963_9
  · exact hv.symm ▸ k963_10
  · exact hv.symm ▸ k963_11
  · exact hv.symm ▸ k963_12
  · exact hv.symm ▸ k963_13
  · exact hv.symm ▸ k963_14
#print axioms close963
end AK3.Cost13.Batch
