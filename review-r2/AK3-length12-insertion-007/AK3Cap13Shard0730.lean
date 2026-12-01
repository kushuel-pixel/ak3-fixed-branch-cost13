import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix730 : List Int := [-6,-1,-1,-1,-1,6]
private def w730_0 : List Int := [-1,-6,-6,-6,-1,-1,-6,-1,-1,-1,-1,6]
private theorem k730_0 : ClosedSkeleton12 w730_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_0 28 (by decide +kernel))
private def w730_1 : List Int := [6,6,-1,6,-1,-1,-6,-1,-1,-1,-1,6]
private theorem k730_1 : ClosedSkeleton12 w730_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_2 : List Int := [-1,6,6,6,-1,-1,-6,-1,-1,-1,-1,6]
private theorem k730_2 : ClosedSkeleton12 w730_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_3 : List Int := [1,-6,-1,-6,-6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_3 : ClosedSkeleton12 w730_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_4 : List Int := [1,-6,1,-6,-6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_4 : ClosedSkeleton12 w730_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w730_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_4 28 (by decide +kernel))
private def w730_5 : List Int := [-1,-1,-6,-1,6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_5 : ClosedSkeleton12 w730_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w730_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 28 (by decide +kernel))
private def w730_6 : List Int := [-1,-1,-6,1,6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_6 : ClosedSkeleton12 w730_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_7 : List Int := [1,-6,-6,-6,1,1,-6,-1,-1,-1,-1,6]
private theorem k730_7 : ClosedSkeleton12 w730_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_8 : List Int := [1,6,6,6,1,1,-6,-1,-1,-1,-1,6]
private theorem k730_8 : ClosedSkeleton12 w730_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_9 : List Int := [-6,-6,-1,-1,-1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_9 : ClosedSkeleton12 w730_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_10 : List Int := [-6,-6,1,1,1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_10 : ClosedSkeleton12 w730_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_11 : List Int := [6,1,1,-6,1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_11 : ClosedSkeleton12 w730_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_12 : List Int := [6,1,1,6,1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_12 : ClosedSkeleton12 w730_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_13 : List Int := [-1,-6,-1,-1,-6,-6,-6,-1,-1,-1,-1,6]
private theorem k730_13 : ClosedSkeleton12 w730_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w730_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_13 28 (by decide +kernel))
private def w730_14 : List Int := [-1,-1,-1,-6,-6,-6,-6,-1,-1,-1,-1,6]
private theorem k730_14 : ClosedSkeleton12 w730_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_15 : List Int := [1,1,1,-6,-6,-6,-6,-1,-1,-1,-1,6]
private theorem k730_15 : ClosedSkeleton12 w730_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket730 : List (List Int) := [w730_0,w730_1,w730_2,w730_3,w730_4,w730_5,w730_6,w730_7,w730_8,w730_9,w730_10,w730_11,w730_12,w730_13,w730_14,w730_15]
private theorem cov730 : dfaShardWords suffix730 6 = bucket730 := by decide +kernel
theorem close730 (v : List Int) (hv : v ∈ dfaShardWords suffix730 6) : ClosedSkeleton12 v := by
  rw [cov730] at hv
  simp only [bucket730,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k730_0
  · exact hv.symm ▸ k730_1
  · exact hv.symm ▸ k730_2
  · exact hv.symm ▸ k730_3
  · exact hv.symm ▸ k730_4
  · exact hv.symm ▸ k730_5
  · exact hv.symm ▸ k730_6
  · exact hv.symm ▸ k730_7
  · exact hv.symm ▸ k730_8
  · exact hv.symm ▸ k730_9
  · exact hv.symm ▸ k730_10
  · exact hv.symm ▸ k730_11
  · exact hv.symm ▸ k730_12
  · exact hv.symm ▸ k730_13
  · exact hv.symm ▸ k730_14
  · exact hv.symm ▸ k730_15
#print axioms close730
end AK3.Cost13.Batch
