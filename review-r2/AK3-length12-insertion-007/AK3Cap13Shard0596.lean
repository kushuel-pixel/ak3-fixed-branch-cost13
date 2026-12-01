import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix596 : List Int := [6,-1,-1,-6,1,-6]
private def w596_0 : List Int := [6,6,6,6,-1,-1,6,-1,-1,-6,1,-6]
private theorem k596_0 : ClosedSkeleton12 w596_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_1 : List Int := [-6,-6,-1,-6,-6,-1,6,-1,-1,-6,1,-6]
private theorem k596_1 : ClosedSkeleton12 w596_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_2 : List Int := [-6,-6,-1,6,6,-1,6,-1,-1,-6,1,-6]
private theorem k596_2 : ClosedSkeleton12 w596_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_3 : List Int := [-6,-6,1,1,1,1,6,-1,-1,-6,1,-6]
private theorem k596_3 : ClosedSkeleton12 w596_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_4 : List Int := [6,1,1,-6,1,1,6,-1,-1,-6,1,-6]
private theorem k596_4 : ClosedSkeleton12 w596_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_5 : List Int := [6,1,1,6,1,1,6,-1,-1,-6,1,-6]
private theorem k596_5 : ClosedSkeleton12 w596_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_6 : List Int := [-1,-6,-1,-1,-6,1,6,-1,-1,-6,1,-6]
private theorem k596_6 : ClosedSkeleton12 w596_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_7 : List Int := [-1,-1,-1,-6,-6,1,6,-1,-1,-6,1,-6]
private theorem k596_7 : ClosedSkeleton12 w596_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_8 : List Int := [1,1,1,-6,-6,1,6,-1,-1,-6,1,-6]
private theorem k596_8 : ClosedSkeleton12 w596_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_9 : List Int := [-6,-1,6,1,6,1,6,-1,-1,-6,1,-6]
private theorem k596_9 : ClosedSkeleton12 w596_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_10 : List Int := [-1,6,-1,-6,-1,6,6,-1,-1,-6,1,-6]
private theorem k596_10 : ClosedSkeleton12 w596_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_11 : List Int := [1,6,-1,6,-1,6,6,-1,-1,-6,1,-6]
private theorem k596_11 : ClosedSkeleton12 w596_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_12 : List Int := [-1,-6,-1,-6,1,6,6,-1,-1,-6,1,-6]
private theorem k596_12 : ClosedSkeleton12 w596_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w596_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w596_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w596_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w596_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w596_12 28 (by decide +kernel))
private def w596_13 : List Int := [-6,1,6,6,1,6,6,-1,-1,-6,1,-6]
private theorem k596_13 : ClosedSkeleton12 w596_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_14 : List Int := [1,-6,-6,1,6,6,6,-1,-1,-6,1,-6]
private theorem k596_14 : ClosedSkeleton12 w596_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_15 : List Int := [6,-1,-1,6,6,6,6,-1,-1,-6,1,-6]
private theorem k596_15 : ClosedSkeleton12 w596_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket596 : List (List Int) := [w596_0,w596_1,w596_2,w596_3,w596_4,w596_5,w596_6,w596_7,w596_8,w596_9,w596_10,w596_11,w596_12,w596_13,w596_14,w596_15]
private theorem cov596 : dfaShardWords suffix596 6 = bucket596 := by decide +kernel
theorem close596 (v : List Int) (hv : v ∈ dfaShardWords suffix596 6) : ClosedSkeleton12 v := by
  rw [cov596] at hv
  simp only [bucket596,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k596_0
  · exact hv.symm ▸ k596_1
  · exact hv.symm ▸ k596_2
  · exact hv.symm ▸ k596_3
  · exact hv.symm ▸ k596_4
  · exact hv.symm ▸ k596_5
  · exact hv.symm ▸ k596_6
  · exact hv.symm ▸ k596_7
  · exact hv.symm ▸ k596_8
  · exact hv.symm ▸ k596_9
  · exact hv.symm ▸ k596_10
  · exact hv.symm ▸ k596_11
  · exact hv.symm ▸ k596_12
  · exact hv.symm ▸ k596_13
  · exact hv.symm ▸ k596_14
  · exact hv.symm ▸ k596_15
#print axioms close596
end AK3.Cost13.Batch
