import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix894 : List Int := [-1,-6,-1,-1,6,6]
private def w894_0 : List Int := [1,-6,-6,-1,-1,-1,-1,-6,-1,-1,6,6]
private theorem k894_0 : ClosedSkeleton12 w894_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_1 : List Int := [-6,1,-6,1,-6,-1,-1,-6,-1,-1,6,6]
private theorem k894_1 : ClosedSkeleton12 w894_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_1 28 (by decide +kernel))
private def w894_2 : List Int := [-6,-6,1,-6,-6,-1,-1,-6,-1,-1,6,6]
private theorem k894_2 : ClosedSkeleton12 w894_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_3 : List Int := [6,-1,-6,-1,6,-1,-1,-6,-1,-1,6,6]
private theorem k894_3 : ClosedSkeleton12 w894_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 28 (by decide +kernel))
private def w894_4 : List Int := [6,-1,6,-1,6,-1,-1,-6,-1,-1,6,6]
private theorem k894_4 : ClosedSkeleton12 w894_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_4 28 (by decide +kernel))
private def w894_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,-6,-1,-1,6,6]
private theorem k894_5 : ClosedSkeleton12 w894_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_6 : List Int := [-1,-1,-6,1,1,-6,-1,-6,-1,-1,6,6]
private theorem k894_6 : ClosedSkeleton12 w894_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_6 28 (by decide +kernel))
private def w894_7 : List Int := [1,1,1,1,-6,-6,-1,-6,-1,-1,6,6]
private theorem k894_7 : ClosedSkeleton12 w894_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_8 : List Int := [-6,-6,-6,-1,-1,6,-1,-6,-1,-1,6,6]
private theorem k894_8 : ClosedSkeleton12 w894_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_9 : List Int := [6,6,6,-1,-1,6,-1,-6,-1,-1,6,6]
private theorem k894_9 : ClosedSkeleton12 w894_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_10 : List Int := [-6,-1,-6,-6,-1,6,-1,-6,-1,-1,6,6]
private theorem k894_10 : ClosedSkeleton12 w894_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_11 : List Int := [-1,-6,1,6,1,6,-1,-6,-1,-1,6,6]
private theorem k894_11 : ClosedSkeleton12 w894_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_12 : List Int := [1,6,6,-1,6,6,-1,-6,-1,-1,6,6]
private theorem k894_12 : ClosedSkeleton12 w894_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_13 : List Int := [1,6,6,1,6,6,-1,-6,-1,-1,6,6]
private theorem k894_13 : ClosedSkeleton12 w894_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_14 : List Int := [-1,-1,6,6,6,6,-1,-6,-1,-1,6,6]
private theorem k894_14 : ClosedSkeleton12 w894_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_14 28 (by decide +kernel))
def bucket894 : List (List Int) := [w894_0,w894_1,w894_2,w894_3,w894_4,w894_5,w894_6,w894_7,w894_8,w894_9,w894_10,w894_11,w894_12,w894_13,w894_14]
private theorem cov894 : dfaShardWords suffix894 6 = bucket894 := by decide +kernel
theorem close894 (v : List Int) (hv : v ∈ dfaShardWords suffix894 6) : ClosedSkeleton12 v := by
  rw [cov894] at hv
  simp only [bucket894,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k894_0
  · exact hv.symm ▸ k894_1
  · exact hv.symm ▸ k894_2
  · exact hv.symm ▸ k894_3
  · exact hv.symm ▸ k894_4
  · exact hv.symm ▸ k894_5
  · exact hv.symm ▸ k894_6
  · exact hv.symm ▸ k894_7
  · exact hv.symm ▸ k894_8
  · exact hv.symm ▸ k894_9
  · exact hv.symm ▸ k894_10
  · exact hv.symm ▸ k894_11
  · exact hv.symm ▸ k894_12
  · exact hv.symm ▸ k894_13
  · exact hv.symm ▸ k894_14
#print axioms close894
end AK3.Cost13.Batch
