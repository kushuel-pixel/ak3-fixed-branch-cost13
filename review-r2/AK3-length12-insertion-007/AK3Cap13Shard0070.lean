import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix70 : List Int := [1,6,1,6,-1,-1]
private def w70_0 : List Int := [1,-6,-1,-6,1,1,1,6,1,6,-1,-1]
private theorem k70_0 : ClosedSkeleton12 w70_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 28 (by decide +kernel))
private def w70_1 : List Int := [1,-6,1,-6,1,1,1,6,1,6,-1,-1]
private theorem k70_1 : ClosedSkeleton12 w70_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_2 : List Int := [6,-1,-1,-6,-6,1,1,6,1,6,-1,-1]
private theorem k70_2 : ClosedSkeleton12 w70_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_3 : List Int := [-6,-6,-1,-1,6,1,1,6,1,6,-1,-1]
private theorem k70_3 : ClosedSkeleton12 w70_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_4 : List Int := [6,1,-6,-1,-1,-6,1,6,1,6,-1,-1]
private theorem k70_4 : ClosedSkeleton12 w70_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_5 : List Int := [6,6,1,-6,-1,-6,1,6,1,6,-1,-1]
private theorem k70_5 : ClosedSkeleton12 w70_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w70_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_5 28 (by decide +kernel))
private def w70_6 : List Int := [-6,1,-6,1,1,-6,1,6,1,6,-1,-1]
private theorem k70_6 : ClosedSkeleton12 w70_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_7 : List Int := [-6,-6,1,-6,1,-6,1,6,1,6,-1,-1]
private theorem k70_7 : ClosedSkeleton12 w70_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w70_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 28 (by decide +kernel))
private def w70_8 : List Int := [1,1,6,-1,-6,-6,1,6,1,6,-1,-1]
private theorem k70_8 : ClosedSkeleton12 w70_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_9 : List Int := [1,6,-1,-6,-6,-6,1,6,1,6,-1,-1]
private theorem k70_9 : ClosedSkeleton12 w70_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_10 : List Int := [6,6,-1,-6,-1,6,1,6,1,6,-1,-1]
private theorem k70_10 : ClosedSkeleton12 w70_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_11 : List Int := [-6,-1,-6,1,1,6,1,6,1,6,-1,-1]
private theorem k70_11 : ClosedSkeleton12 w70_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 28 (by decide +kernel))
private def w70_12 : List Int := [1,6,-1,6,6,6,1,6,1,6,-1,-1]
private theorem k70_12 : ClosedSkeleton12 w70_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w70_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_12 28 (by decide +kernel))
def bucket70 : List (List Int) := [w70_0,w70_1,w70_2,w70_3,w70_4,w70_5,w70_6,w70_7,w70_8,w70_9,w70_10,w70_11,w70_12]
private theorem cov70 : dfaShardWords suffix70 6 = bucket70 := by decide +kernel
theorem close70 (v : List Int) (hv : v ∈ dfaShardWords suffix70 6) : ClosedSkeleton12 v := by
  rw [cov70] at hv
  simp only [bucket70,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k70_0
  · exact hv.symm ▸ k70_1
  · exact hv.symm ▸ k70_2
  · exact hv.symm ▸ k70_3
  · exact hv.symm ▸ k70_4
  · exact hv.symm ▸ k70_5
  · exact hv.symm ▸ k70_6
  · exact hv.symm ▸ k70_7
  · exact hv.symm ▸ k70_8
  · exact hv.symm ▸ k70_9
  · exact hv.symm ▸ k70_10
  · exact hv.symm ▸ k70_11
  · exact hv.symm ▸ k70_12
#print axioms close70
end AK3.Cost13.Batch
