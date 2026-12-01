import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix774 : List Int := [-1,-1,-6,-6,-1,6]
private def w774_0 : List Int := [-6,-6,-1,-1,-1,-1,-1,-1,-6,-6,-1,6]
private theorem k774_0 : ClosedSkeleton12 w774_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_1 : List Int := [-1,-6,-1,-1,-6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_1 : ClosedSkeleton12 w774_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_2 : List Int := [-1,-1,-1,-6,-6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_2 : ClosedSkeleton12 w774_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_3 : List Int := [1,1,1,-6,-6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_3 : ClosedSkeleton12 w774_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_4 : List Int := [-6,-1,6,1,6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_4 : ClosedSkeleton12 w774_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_5 : List Int := [6,-1,-1,-1,-1,-6,-1,-1,-6,-6,-1,6]
private theorem k774_5 : ClosedSkeleton12 w774_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_6 : List Int := [-1,-6,1,-6,-1,-6,-1,-1,-6,-6,-1,6]
private theorem k774_6 : ClosedSkeleton12 w774_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w774_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_6 28 (by decide +kernel))
private def w774_7 : List Int := [1,6,1,-6,1,-6,-1,-1,-6,-6,-1,6]
private theorem k774_7 : ClosedSkeleton12 w774_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_8 : List Int := [-6,-6,1,1,-6,-6,-1,-1,-6,-6,-1,6]
private theorem k774_8 : ClosedSkeleton12 w774_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 28 (by decide +kernel))
private def w774_9 : List Int := [6,1,1,-6,-6,-6,-1,-1,-6,-6,-1,6]
private theorem k774_9 : ClosedSkeleton12 w774_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_10 : List Int := [6,-1,-1,-1,-1,6,-1,-1,-6,-6,-1,6]
private theorem k774_10 : ClosedSkeleton12 w774_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_11 : List Int := [-1,-6,1,-6,-1,6,-1,-1,-6,-6,-1,6]
private theorem k774_11 : ClosedSkeleton12 w774_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w774_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_11 28 (by decide +kernel))
private def w774_12 : List Int := [1,6,1,-6,1,6,-1,-1,-6,-6,-1,6]
private theorem k774_12 : ClosedSkeleton12 w774_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_13 : List Int := [-6,-6,1,1,6,6,-1,-1,-6,-6,-1,6]
private theorem k774_13 : ClosedSkeleton12 w774_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_14 : List Int := [6,1,1,6,6,6,-1,-1,-6,-6,-1,6]
private theorem k774_14 : ClosedSkeleton12 w774_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket774 : List (List Int) := [w774_0,w774_1,w774_2,w774_3,w774_4,w774_5,w774_6,w774_7,w774_8,w774_9,w774_10,w774_11,w774_12,w774_13,w774_14]
private theorem cov774 : dfaShardWords suffix774 6 = bucket774 := by decide +kernel
theorem close774 (v : List Int) (hv : v ∈ dfaShardWords suffix774 6) : ClosedSkeleton12 v := by
  rw [cov774] at hv
  simp only [bucket774,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k774_0
  · exact hv.symm ▸ k774_1
  · exact hv.symm ▸ k774_2
  · exact hv.symm ▸ k774_3
  · exact hv.symm ▸ k774_4
  · exact hv.symm ▸ k774_5
  · exact hv.symm ▸ k774_6
  · exact hv.symm ▸ k774_7
  · exact hv.symm ▸ k774_8
  · exact hv.symm ▸ k774_9
  · exact hv.symm ▸ k774_10
  · exact hv.symm ▸ k774_11
  · exact hv.symm ▸ k774_12
  · exact hv.symm ▸ k774_13
  · exact hv.symm ▸ k774_14
#print axioms close774
end AK3.Cost13.Batch
