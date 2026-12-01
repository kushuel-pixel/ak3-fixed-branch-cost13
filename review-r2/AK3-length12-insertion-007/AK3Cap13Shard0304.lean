import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix304 : List Int := [1,6,-1,6,1,1]
private def w304_0 : List Int := [-1,-6,-1,-6,1,1,1,6,-1,6,1,1]
private theorem k304_0 : ClosedSkeleton12 w304_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_1 : List Int := [-6,1,6,6,1,1,1,6,-1,6,1,1]
private theorem k304_1 : ClosedSkeleton12 w304_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_2 : List Int := [-6,-6,-1,-1,-6,1,1,6,-1,6,1,1]
private theorem k304_2 : ClosedSkeleton12 w304_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_3 : List Int := [1,-6,-6,1,6,1,1,6,-1,6,1,1]
private theorem k304_3 : ClosedSkeleton12 w304_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_4 : List Int := [6,-1,-1,6,6,1,1,6,-1,6,1,1]
private theorem k304_4 : ClosedSkeleton12 w304_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_5 : List Int := [6,6,-1,-6,-1,-6,1,6,-1,6,1,1]
private theorem k304_5 : ClosedSkeleton12 w304_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w304_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_5 28 (by decide +kernel))
private def w304_6 : List Int := [-6,-1,-6,1,1,-6,1,6,-1,6,1,1]
private theorem k304_6 : ClosedSkeleton12 w304_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_7 : List Int := [-1,-1,6,-1,-6,-6,1,6,-1,6,1,1]
private theorem k304_7 : ClosedSkeleton12 w304_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w304_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w304_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w304_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w304_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_7 28 (by decide +kernel))
private def w304_8 : List Int := [6,1,6,-1,-1,6,1,6,-1,6,1,1]
private theorem k304_8 : ClosedSkeleton12 w304_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w304_9 : List Int := [-6,-6,1,6,1,6,1,6,-1,6,1,1]
private theorem k304_9 : ClosedSkeleton12 w304_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w304_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w304_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w304_9 28 (by decide +kernel))
private def w304_10 : List Int := [1,1,6,-1,6,6,1,6,-1,6,1,1]
private theorem k304_10 : ClosedSkeleton12 w304_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket304 : List (List Int) := [w304_0,w304_1,w304_2,w304_3,w304_4,w304_5,w304_6,w304_7,w304_8,w304_9,w304_10]
private theorem cov304 : dfaShardWords suffix304 6 = bucket304 := by decide +kernel
theorem close304 (v : List Int) (hv : v ∈ dfaShardWords suffix304 6) : ClosedSkeleton12 v := by
  rw [cov304] at hv
  simp only [bucket304,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k304_0
  · exact hv.symm ▸ k304_1
  · exact hv.symm ▸ k304_2
  · exact hv.symm ▸ k304_3
  · exact hv.symm ▸ k304_4
  · exact hv.symm ▸ k304_5
  · exact hv.symm ▸ k304_6
  · exact hv.symm ▸ k304_7
  · exact hv.symm ▸ k304_8
  · exact hv.symm ▸ k304_9
  · exact hv.symm ▸ k304_10
#print axioms close304
end AK3.Cost13.Batch
