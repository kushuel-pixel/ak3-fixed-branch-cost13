import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix272 : List Int := [6,-1,-1,-6,1,1]
private def w272_0 : List Int := [6,-1,-6,-1,-1,-1,6,-1,-1,-6,1,1]
private theorem k272_0 : ClosedSkeleton12 w272_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_1 : List Int := [6,-1,6,-1,-1,-1,6,-1,-1,-6,1,1]
private theorem k272_1 : ClosedSkeleton12 w272_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_2 : List Int := [-6,-1,-1,-1,-6,-1,6,-1,-1,-6,1,1]
private theorem k272_2 : ClosedSkeleton12 w272_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_3 : List Int := [-6,1,1,1,-6,-1,6,-1,-1,-6,1,1]
private theorem k272_3 : ClosedSkeleton12 w272_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_4 : List Int := [1,1,-6,1,-6,-1,6,-1,-1,-6,1,1]
private theorem k272_4 : ClosedSkeleton12 w272_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_5 : List Int := [-1,-6,1,6,6,-1,6,-1,-1,-6,1,1]
private theorem k272_5 : ClosedSkeleton12 w272_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 28 (by decide +kernel))
private def w272_6 : List Int := [6,-1,-6,1,1,1,6,-1,-1,-6,1,1]
private theorem k272_6 : ClosedSkeleton12 w272_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_7 : List Int := [6,-1,6,1,1,1,6,-1,-1,-6,1,1]
private theorem k272_7 : ClosedSkeleton12 w272_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_7 28 (by decide +kernel))
private def w272_8 : List Int := [-1,-1,-1,6,1,1,6,-1,-1,-6,1,1]
private theorem k272_8 : ClosedSkeleton12 w272_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_8 28 (by decide +kernel))
private def w272_9 : List Int := [1,1,1,6,1,1,6,-1,-1,-6,1,1]
private theorem k272_9 : ClosedSkeleton12 w272_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_10 : List Int := [-1,-1,6,1,-6,1,6,-1,-1,-6,1,1]
private theorem k272_10 : ClosedSkeleton12 w272_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_11 : List Int := [6,1,-6,-6,-6,1,6,-1,-1,-6,1,1]
private theorem k272_11 : ClosedSkeleton12 w272_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_12 : List Int := [1,6,1,6,6,1,6,-1,-1,-6,1,1]
private theorem k272_12 : ClosedSkeleton12 w272_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_13 : List Int := [6,1,6,6,6,1,6,-1,-1,-6,1,1]
private theorem k272_13 : ClosedSkeleton12 w272_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_13 28 (by decide +kernel))
private def w272_14 : List Int := [6,6,6,6,-1,6,6,-1,-1,-6,1,1]
private theorem k272_14 : ClosedSkeleton12 w272_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_14 28 (by decide +kernel))
private def w272_15 : List Int := [-6,-6,-1,6,6,6,6,-1,-1,-6,1,1]
private theorem k272_15 : ClosedSkeleton12 w272_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_15 28 (by decide +kernel))
def bucket272 : List (List Int) := [w272_0,w272_1,w272_2,w272_3,w272_4,w272_5,w272_6,w272_7,w272_8,w272_9,w272_10,w272_11,w272_12,w272_13,w272_14,w272_15]
private theorem cov272 : dfaShardWords suffix272 6 = bucket272 := by decide +kernel
theorem close272 (v : List Int) (hv : v ∈ dfaShardWords suffix272 6) : ClosedSkeleton12 v := by
  rw [cov272] at hv
  simp only [bucket272,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k272_0
  · exact hv.symm ▸ k272_1
  · exact hv.symm ▸ k272_2
  · exact hv.symm ▸ k272_3
  · exact hv.symm ▸ k272_4
  · exact hv.symm ▸ k272_5
  · exact hv.symm ▸ k272_6
  · exact hv.symm ▸ k272_7
  · exact hv.symm ▸ k272_8
  · exact hv.symm ▸ k272_9
  · exact hv.symm ▸ k272_10
  · exact hv.symm ▸ k272_11
  · exact hv.symm ▸ k272_12
  · exact hv.symm ▸ k272_13
  · exact hv.symm ▸ k272_14
  · exact hv.symm ▸ k272_15
#print axioms close272
end AK3.Cost13.Batch
