import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix240 : List Int := [-1,6,6,6,6,-1]
private def w240_0 : List Int := [-1,-6,-1,-1,-1,-1,-1,6,6,6,6,-1]
private theorem k240_0 : ClosedSkeleton12 w240_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_1 : List Int := [-1,-1,-1,-6,-1,-1,-1,6,6,6,6,-1]
private theorem k240_1 : ClosedSkeleton12 w240_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_2 : List Int := [1,1,1,-6,-1,-1,-1,6,6,6,6,-1]
private theorem k240_2 : ClosedSkeleton12 w240_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 28 (by decide +kernel))
private def w240_3 : List Int := [-6,-6,-6,-1,-6,-1,-1,6,6,6,6,-1]
private theorem k240_3 : ClosedSkeleton12 w240_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_4 : List Int := [6,6,6,-1,-6,-1,-1,6,6,6,6,-1]
private theorem k240_4 : ClosedSkeleton12 w240_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_5 : List Int := [-6,-1,-6,-6,-6,-1,-1,6,6,6,6,-1]
private theorem k240_5 : ClosedSkeleton12 w240_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_6 : List Int := [-6,-1,6,6,6,-1,-1,6,6,6,6,-1]
private theorem k240_6 : ClosedSkeleton12 w240_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_7 : List Int := [-6,-1,-1,6,-1,-6,-1,6,6,6,6,-1]
private theorem k240_7 : ClosedSkeleton12 w240_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_8 : List Int := [-6,-1,-1,6,1,-6,-1,6,6,6,6,-1]
private theorem k240_8 : ClosedSkeleton12 w240_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w240_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_8 28 (by decide +kernel))
private def w240_9 : List Int := [6,1,-6,-1,-6,-6,-1,6,6,6,6,-1]
private theorem k240_9 : ClosedSkeleton12 w240_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w240_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_9 28 (by decide +kernel))
private def w240_10 : List Int := [6,6,1,-6,-6,-6,-1,6,6,6,6,-1]
private theorem k240_10 : ClosedSkeleton12 w240_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w240_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 28 (by decide +kernel))
private def w240_11 : List Int := [6,-1,-1,-6,-1,6,-1,6,6,6,6,-1]
private theorem k240_11 : ClosedSkeleton12 w240_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_12 : List Int := [-6,1,6,-1,6,6,-1,6,6,6,6,-1]
private theorem k240_12 : ClosedSkeleton12 w240_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_13 : List Int := [-6,1,6,1,6,6,-1,6,6,6,6,-1]
private theorem k240_13 : ClosedSkeleton12 w240_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_14 : List Int := [6,6,1,6,6,6,-1,6,6,6,6,-1]
private theorem k240_14 : ClosedSkeleton12 w240_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket240 : List (List Int) := [w240_0,w240_1,w240_2,w240_3,w240_4,w240_5,w240_6,w240_7,w240_8,w240_9,w240_10,w240_11,w240_12,w240_13,w240_14]
private theorem cov240 : dfaShardWords suffix240 6 = bucket240 := by decide +kernel
theorem close240 (v : List Int) (hv : v ∈ dfaShardWords suffix240 6) : ClosedSkeleton12 v := by
  rw [cov240] at hv
  simp only [bucket240,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k240_0
  · exact hv.symm ▸ k240_1
  · exact hv.symm ▸ k240_2
  · exact hv.symm ▸ k240_3
  · exact hv.symm ▸ k240_4
  · exact hv.symm ▸ k240_5
  · exact hv.symm ▸ k240_6
  · exact hv.symm ▸ k240_7
  · exact hv.symm ▸ k240_8
  · exact hv.symm ▸ k240_9
  · exact hv.symm ▸ k240_10
  · exact hv.symm ▸ k240_11
  · exact hv.symm ▸ k240_12
  · exact hv.symm ▸ k240_13
  · exact hv.symm ▸ k240_14
#print axioms close240
end AK3.Cost13.Batch
