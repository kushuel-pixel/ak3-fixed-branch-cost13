import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix645 : List Int := [-1,6,6,6,1,-6]
private def w645_0 : List Int := [1,1,6,-1,-1,-1,-1,6,6,6,1,-6]
private theorem k645_0 : ClosedSkeleton12 w645_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_1 : List Int := [1,6,-1,-6,-1,-1,-1,6,6,6,1,-6]
private theorem k645_1 : ClosedSkeleton12 w645_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_2 : List Int := [-1,-6,-6,1,-6,-1,-1,6,6,6,1,-6]
private theorem k645_2 : ClosedSkeleton12 w645_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_3 : List Int := [-1,-6,-6,1,6,-1,-1,6,6,6,1,-6]
private theorem k645_3 : ClosedSkeleton12 w645_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,6,6,6,1,-6]
private theorem k645_4 : ClosedSkeleton12 w645_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_4 28 (by decide +kernel))
private def w645_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,6,6,6,1,-6]
private theorem k645_5 : ClosedSkeleton12 w645_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_6 : List Int := [1,1,1,-6,-1,-6,-1,6,6,6,1,-6]
private theorem k645_6 : ClosedSkeleton12 w645_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_7 : List Int := [-1,-6,1,1,1,-6,-1,6,6,6,1,-6]
private theorem k645_7 : ClosedSkeleton12 w645_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_7 28 (by decide +kernel))
private def w645_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,6,6,6,1,-6]
private theorem k645_8 : ClosedSkeleton12 w645_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_8 28 (by decide +kernel))
private def w645_9 : List Int := [6,6,6,-1,-6,-6,-1,6,6,6,1,-6]
private theorem k645_9 : ClosedSkeleton12 w645_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,6,6,6,1,-6]
private theorem k645_10 : ClosedSkeleton12 w645_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_10 28 (by decide +kernel))
private def w645_11 : List Int := [1,-6,-6,-6,1,6,-1,6,6,6,1,-6]
private theorem k645_11 : ClosedSkeleton12 w645_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_12 : List Int := [1,6,6,6,1,6,-1,6,6,6,1,-6]
private theorem k645_12 : ClosedSkeleton12 w645_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_12 28 (by decide +kernel))
def bucket645 : List (List Int) := [w645_0,w645_1,w645_2,w645_3,w645_4,w645_5,w645_6,w645_7,w645_8,w645_9,w645_10,w645_11,w645_12]
private theorem cov645 : dfaShardWords suffix645 6 = bucket645 := by decide +kernel
theorem close645 (v : List Int) (hv : v ∈ dfaShardWords suffix645 6) : ClosedSkeleton12 v := by
  rw [cov645] at hv
  simp only [bucket645,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k645_0
  · exact hv.symm ▸ k645_1
  · exact hv.symm ▸ k645_2
  · exact hv.symm ▸ k645_3
  · exact hv.symm ▸ k645_4
  · exact hv.symm ▸ k645_5
  · exact hv.symm ▸ k645_6
  · exact hv.symm ▸ k645_7
  · exact hv.symm ▸ k645_8
  · exact hv.symm ▸ k645_9
  · exact hv.symm ▸ k645_10
  · exact hv.symm ▸ k645_11
  · exact hv.symm ▸ k645_12
#print axioms close645
end AK3.Cost13.Batch
