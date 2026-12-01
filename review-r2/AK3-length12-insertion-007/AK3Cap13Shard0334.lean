import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix334 : List Int := [-6,-1,-6,-1,-6,1]
private def w334_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-1,-6,-1,-6,1]
private theorem k334_0 : ClosedSkeleton12 w334_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-1,-6,-1,-6,1]
private theorem k334_1 : ClosedSkeleton12 w334_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w334_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_1 28 (by decide +kernel))
private def w334_2 : List Int := [6,6,6,-1,6,-1,-6,-1,-6,-1,-6,1]
private theorem k334_2 : ClosedSkeleton12 w334_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_3 : List Int := [6,6,-1,-6,1,1,-6,-1,-6,-1,-6,1]
private theorem k334_3 : ClosedSkeleton12 w334_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_3 28 (by decide +kernel))
private def w334_4 : List Int := [1,1,6,1,-6,1,-6,-1,-6,-1,-6,1]
private theorem k334_4 : ClosedSkeleton12 w334_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_5 : List Int := [-1,6,1,-6,-6,1,-6,-1,-6,-1,-6,1]
private theorem k334_5 : ClosedSkeleton12 w334_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 28 (by decide +kernel))
private def w334_6 : List Int := [1,1,6,1,6,1,-6,-1,-6,-1,-6,1]
private theorem k334_6 : ClosedSkeleton12 w334_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_7 : List Int := [-1,6,1,6,6,1,-6,-1,-6,-1,-6,1]
private theorem k334_7 : ClosedSkeleton12 w334_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w334_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_7 28 (by decide +kernel))
private def w334_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-1,-6,-1,-6,1]
private theorem k334_8 : ClosedSkeleton12 w334_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_9 : List Int := [1,-6,-6,1,1,-6,-6,-1,-6,-1,-6,1]
private theorem k334_9 : ClosedSkeleton12 w334_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_10 : List Int := [6,-1,-1,6,1,-6,-6,-1,-6,-1,-6,1]
private theorem k334_10 : ClosedSkeleton12 w334_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-1,-6,-1,-6,1]
private theorem k334_11 : ClosedSkeleton12 w334_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w334_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_11 28 (by decide +kernel))
private def w334_12 : List Int := [6,1,-6,1,-6,-6,-6,-1,-6,-1,-6,1]
private theorem k334_12 : ClosedSkeleton12 w334_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket334 : List (List Int) := [w334_0,w334_1,w334_2,w334_3,w334_4,w334_5,w334_6,w334_7,w334_8,w334_9,w334_10,w334_11,w334_12]
private theorem cov334 : dfaShardWords suffix334 6 = bucket334 := by decide +kernel
theorem close334 (v : List Int) (hv : v ∈ dfaShardWords suffix334 6) : ClosedSkeleton12 v := by
  rw [cov334] at hv
  simp only [bucket334,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k334_0
  · exact hv.symm ▸ k334_1
  · exact hv.symm ▸ k334_2
  · exact hv.symm ▸ k334_3
  · exact hv.symm ▸ k334_4
  · exact hv.symm ▸ k334_5
  · exact hv.symm ▸ k334_6
  · exact hv.symm ▸ k334_7
  · exact hv.symm ▸ k334_8
  · exact hv.symm ▸ k334_9
  · exact hv.symm ▸ k334_10
  · exact hv.symm ▸ k334_11
  · exact hv.symm ▸ k334_12
#print axioms close334
end AK3.Cost13.Batch
