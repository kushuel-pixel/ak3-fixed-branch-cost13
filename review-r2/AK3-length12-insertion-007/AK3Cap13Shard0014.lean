import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix14 : List Int := [6,1,-6,-1,-1,-1]
private def w14_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,-6,-1,-1,-1]
private theorem k14_0 : ClosedSkeleton12 w14_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_1 : List Int := [-1,-6,1,1,-6,-1,6,1,-6,-1,-1,-1]
private theorem k14_1 : ClosedSkeleton12 w14_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_2 : List Int := [-6,1,6,-1,6,-1,6,1,-6,-1,-1,-1]
private theorem k14_2 : ClosedSkeleton12 w14_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 28 (by decide +kernel))
private def w14_3 : List Int := [-6,1,6,1,6,-1,6,1,-6,-1,-1,-1]
private theorem k14_3 : ClosedSkeleton12 w14_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_4 : List Int := [6,6,1,6,6,-1,6,1,-6,-1,-1,-1]
private theorem k14_4 : ClosedSkeleton12 w14_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_5 : List Int := [-6,-1,-1,-6,1,1,6,1,-6,-1,-1,-1]
private theorem k14_5 : ClosedSkeleton12 w14_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_6 : List Int := [6,-1,-6,-1,-6,1,6,1,-6,-1,-1,-1]
private theorem k14_6 : ClosedSkeleton12 w14_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w14_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_6 28 (by decide +kernel))
private def w14_7 : List Int := [6,-1,6,-1,-6,1,6,1,-6,-1,-1,-1]
private theorem k14_7 : ClosedSkeleton12 w14_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_8 : List Int := [1,6,-1,-1,6,1,6,1,-6,-1,-1,-1]
private theorem k14_8 : ClosedSkeleton12 w14_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_9 : List Int := [-6,-6,1,6,6,1,6,1,-6,-1,-1,-1]
private theorem k14_9 : ClosedSkeleton12 w14_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w14_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 28 (by decide +kernel))
private def w14_10 : List Int := [1,-6,-1,-6,-1,6,6,1,-6,-1,-1,-1]
private theorem k14_10 : ClosedSkeleton12 w14_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w14_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_10 28 (by decide +kernel))
private def w14_11 : List Int := [1,-6,1,-6,-1,6,6,1,-6,-1,-1,-1]
private theorem k14_11 : ClosedSkeleton12 w14_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_12 : List Int := [-1,-1,6,1,1,6,6,1,-6,-1,-1,-1]
private theorem k14_12 : ClosedSkeleton12 w14_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_13 : List Int := [6,1,-6,-6,1,6,6,1,-6,-1,-1,-1]
private theorem k14_13 : ClosedSkeleton12 w14_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_14 : List Int := [-1,-6,-6,-1,6,6,6,1,-6,-1,-1,-1]
private theorem k14_14 : ClosedSkeleton12 w14_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket14 : List (List Int) := [w14_0,w14_1,w14_2,w14_3,w14_4,w14_5,w14_6,w14_7,w14_8,w14_9,w14_10,w14_11,w14_12,w14_13,w14_14]
private theorem cov14 : dfaShardWords suffix14 6 = bucket14 := by decide +kernel
theorem close14 (v : List Int) (hv : v ∈ dfaShardWords suffix14 6) : ClosedSkeleton12 v := by
  rw [cov14] at hv
  simp only [bucket14,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k14_0
  · exact hv.symm ▸ k14_1
  · exact hv.symm ▸ k14_2
  · exact hv.symm ▸ k14_3
  · exact hv.symm ▸ k14_4
  · exact hv.symm ▸ k14_5
  · exact hv.symm ▸ k14_6
  · exact hv.symm ▸ k14_7
  · exact hv.symm ▸ k14_8
  · exact hv.symm ▸ k14_9
  · exact hv.symm ▸ k14_10
  · exact hv.symm ▸ k14_11
  · exact hv.symm ▸ k14_12
  · exact hv.symm ▸ k14_13
  · exact hv.symm ▸ k14_14
#print axioms close14
end AK3.Cost13.Batch
