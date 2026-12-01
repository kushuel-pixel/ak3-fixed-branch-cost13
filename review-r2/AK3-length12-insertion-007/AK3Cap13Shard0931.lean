import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix931 : List Int := [-6,1,-6,1,6,6]
private def w931_0 : List Int := [-6,-1,-1,-6,-1,-1,-6,1,-6,1,6,6]
private theorem k931_0 : ClosedSkeleton12 w931_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_1 : List Int := [-6,-1,-6,-1,-6,-1,-6,1,-6,1,6,6]
private theorem k931_1 : ClosedSkeleton12 w931_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w931_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_1 28 (by decide +kernel))
private def w931_2 : List Int := [-1,6,1,1,-6,-1,-6,1,-6,1,6,6]
private theorem k931_2 : ClosedSkeleton12 w931_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w931_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_2 28 (by decide +kernel))
private def w931_3 : List Int := [1,6,1,1,6,-1,-6,1,-6,1,6,6]
private theorem k931_3 : ClosedSkeleton12 w931_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_4 : List Int := [6,1,6,1,6,-1,-6,1,-6,1,6,6]
private theorem k931_4 : ClosedSkeleton12 w931_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_5 : List Int := [-1,-6,1,1,-6,1,-6,1,-6,1,6,6]
private theorem k931_5 : ClosedSkeleton12 w931_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_6 : List Int := [-6,1,6,-1,6,1,-6,1,-6,1,6,6]
private theorem k931_6 : ClosedSkeleton12 w931_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_7 : List Int := [-6,1,6,1,6,1,-6,1,-6,1,6,6]
private theorem k931_7 : ClosedSkeleton12 w931_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_8 : List Int := [6,6,1,6,6,1,-6,1,-6,1,6,6]
private theorem k931_8 : ClosedSkeleton12 w931_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_9 : List Int := [6,-1,-6,-6,-1,-6,-6,1,-6,1,6,6]
private theorem k931_9 : ClosedSkeleton12 w931_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w931_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w931_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w931_9 28 (by decide +kernel))
private def w931_10 : List Int := [6,-1,6,6,-1,-6,-6,1,-6,1,6,6]
private theorem k931_10 : ClosedSkeleton12 w931_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_11 : List Int := [6,1,1,1,1,-6,-6,1,-6,1,6,6]
private theorem k931_11 : ClosedSkeleton12 w931_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_12 : List Int := [-1,-6,1,-6,1,-6,-6,1,-6,1,6,6]
private theorem k931_12 : ClosedSkeleton12 w931_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w931_13 : List Int := [1,-6,-6,1,-6,-6,-6,1,-6,1,6,6]
private theorem k931_13 : ClosedSkeleton12 w931_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket931 : List (List Int) := [w931_0,w931_1,w931_2,w931_3,w931_4,w931_5,w931_6,w931_7,w931_8,w931_9,w931_10,w931_11,w931_12,w931_13]
private theorem cov931 : dfaShardWords suffix931 6 = bucket931 := by decide +kernel
theorem close931 (v : List Int) (hv : v ∈ dfaShardWords suffix931 6) : ClosedSkeleton12 v := by
  rw [cov931] at hv
  simp only [bucket931,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k931_0
  · exact hv.symm ▸ k931_1
  · exact hv.symm ▸ k931_2
  · exact hv.symm ▸ k931_3
  · exact hv.symm ▸ k931_4
  · exact hv.symm ▸ k931_5
  · exact hv.symm ▸ k931_6
  · exact hv.symm ▸ k931_7
  · exact hv.symm ▸ k931_8
  · exact hv.symm ▸ k931_9
  · exact hv.symm ▸ k931_10
  · exact hv.symm ▸ k931_11
  · exact hv.symm ▸ k931_12
  · exact hv.symm ▸ k931_13
#print axioms close931
end AK3.Cost13.Batch
