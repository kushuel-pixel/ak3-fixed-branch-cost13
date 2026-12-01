import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix971 : List Int := [6,6,6,6,6,6]
private def w971_0 : List Int := [-6,-1,6,-1,-1,-1,6,6,6,6,6,6]
private theorem k971_0 : ClosedSkeleton12 w971_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_1 : List Int := [1,-6,-6,-6,-1,-1,6,6,6,6,6,6]
private theorem k971_1 : ClosedSkeleton12 w971_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_2 : List Int := [1,6,6,6,-1,-1,6,6,6,6,6,6]
private theorem k971_2 : ClosedSkeleton12 w971_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_3 : List Int := [6,-1,-1,-1,-6,-1,6,6,6,6,6,6]
private theorem k971_3 : ClosedSkeleton12 w971_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_4 : List Int := [6,1,1,1,-6,-1,6,6,6,6,6,6]
private theorem k971_4 : ClosedSkeleton12 w971_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w971_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w971_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_4 28 (by decide +kernel))
private def w971_5 : List Int := [-1,-6,1,-6,-6,-1,6,6,6,6,6,6]
private theorem k971_5 : ClosedSkeleton12 w971_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_6 : List Int := [-6,-1,-1,-1,6,-1,6,6,6,6,6,6]
private theorem k971_6 : ClosedSkeleton12 w971_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w971_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w971_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w971_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_6 28 (by decide +kernel))
private def w971_7 : List Int := [-6,1,1,1,6,-1,6,6,6,6,6,6]
private theorem k971_7 : ClosedSkeleton12 w971_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_8 : List Int := [1,1,-6,1,6,-1,6,6,6,6,6,6]
private theorem k971_8 : ClosedSkeleton12 w971_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_9 : List Int := [-6,-1,6,1,1,1,6,6,6,6,6,6]
private theorem k971_9 : ClosedSkeleton12 w971_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_10 : List Int := [1,-6,-1,-6,-6,1,6,6,6,6,6,6]
private theorem k971_10 : ClosedSkeleton12 w971_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_11 : List Int := [1,-6,1,-6,-6,1,6,6,6,6,6,6]
private theorem k971_11 : ClosedSkeleton12 w971_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_12 : List Int := [-1,-1,-6,-1,6,1,6,6,6,6,6,6]
private theorem k971_12 : ClosedSkeleton12 w971_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_13 : List Int := [-1,-1,-6,1,6,1,6,6,6,6,6,6]
private theorem k971_13 : ClosedSkeleton12 w971_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_14 : List Int := [-6,-6,-6,-6,-1,6,6,6,6,6,6,6]
private theorem k971_14 : ClosedSkeleton12 w971_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w971_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 28 (by decide +kernel))
def bucket971 : List (List Int) := [w971_0,w971_1,w971_2,w971_3,w971_4,w971_5,w971_6,w971_7,w971_8,w971_9,w971_10,w971_11,w971_12,w971_13,w971_14]
private theorem cov971 : dfaShardWords suffix971 6 = bucket971 := by decide +kernel
theorem close971 (v : List Int) (hv : v ∈ dfaShardWords suffix971 6) : ClosedSkeleton12 v := by
  rw [cov971] at hv
  simp only [bucket971,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k971_0
  · exact hv.symm ▸ k971_1
  · exact hv.symm ▸ k971_2
  · exact hv.symm ▸ k971_3
  · exact hv.symm ▸ k971_4
  · exact hv.symm ▸ k971_5
  · exact hv.symm ▸ k971_6
  · exact hv.symm ▸ k971_7
  · exact hv.symm ▸ k971_8
  · exact hv.symm ▸ k971_9
  · exact hv.symm ▸ k971_10
  · exact hv.symm ▸ k971_11
  · exact hv.symm ▸ k971_12
  · exact hv.symm ▸ k971_13
  · exact hv.symm ▸ k971_14
#print axioms close971
end AK3.Cost13.Batch
