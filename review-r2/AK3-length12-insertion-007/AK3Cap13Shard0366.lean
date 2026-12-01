import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix366 : List Int := [-1,-6,-6,1,-6,1]
private def w366_0 : List Int := [1,1,6,-1,-1,-1,-1,-6,-6,1,-6,1]
private theorem k366_0 : ClosedSkeleton12 w366_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_1 : List Int := [1,6,-1,-6,-1,-1,-1,-6,-6,1,-6,1]
private theorem k366_1 : ClosedSkeleton12 w366_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-6,-6,1,-6,1]
private theorem k366_2 : ClosedSkeleton12 w366_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_3 : List Int := [-1,-6,-6,1,6,-1,-1,-6,-6,1,-6,1]
private theorem k366_3 : ClosedSkeleton12 w366_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-6,-6,1,-6,1]
private theorem k366_4 : ClosedSkeleton12 w366_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-6,-6,1,-6,1]
private theorem k366_5 : ClosedSkeleton12 w366_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_6 : List Int := [1,1,1,-6,-1,-6,-1,-6,-6,1,-6,1]
private theorem k366_6 : ClosedSkeleton12 w366_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w366_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 28 (by decide +kernel))
private def w366_7 : List Int := [-1,-6,1,1,1,-6,-1,-6,-6,1,-6,1]
private theorem k366_7 : ClosedSkeleton12 w366_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-6,-6,1,-6,1]
private theorem k366_8 : ClosedSkeleton12 w366_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w366_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_8 28 (by decide +kernel))
private def w366_9 : List Int := [6,6,6,-1,-6,-6,-1,-6,-6,1,-6,1]
private theorem k366_9 : ClosedSkeleton12 w366_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-6,-6,1,-6,1]
private theorem k366_10 : ClosedSkeleton12 w366_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_11 : List Int := [1,-6,-6,-6,1,6,-1,-6,-6,1,-6,1]
private theorem k366_11 : ClosedSkeleton12 w366_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 28 (by decide +kernel))
private def w366_12 : List Int := [1,6,6,6,1,6,-1,-6,-6,1,-6,1]
private theorem k366_12 : ClosedSkeleton12 w366_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_12 28 (by decide +kernel))
def bucket366 : List (List Int) := [w366_0,w366_1,w366_2,w366_3,w366_4,w366_5,w366_6,w366_7,w366_8,w366_9,w366_10,w366_11,w366_12]
private theorem cov366 : dfaShardWords suffix366 6 = bucket366 := by decide +kernel
theorem close366 (v : List Int) (hv : v ∈ dfaShardWords suffix366 6) : ClosedSkeleton12 v := by
  rw [cov366] at hv
  simp only [bucket366,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k366_0
  · exact hv.symm ▸ k366_1
  · exact hv.symm ▸ k366_2
  · exact hv.symm ▸ k366_3
  · exact hv.symm ▸ k366_4
  · exact hv.symm ▸ k366_5
  · exact hv.symm ▸ k366_6
  · exact hv.symm ▸ k366_7
  · exact hv.symm ▸ k366_8
  · exact hv.symm ▸ k366_9
  · exact hv.symm ▸ k366_10
  · exact hv.symm ▸ k366_11
  · exact hv.symm ▸ k366_12
#print axioms close366
end AK3.Cost13.Batch
