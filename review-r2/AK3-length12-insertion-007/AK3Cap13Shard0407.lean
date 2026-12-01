import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix407 : List Int := [6,-1,-1,-1,6,1]
private def w407_0 : List Int := [1,-6,-6,-1,-1,-1,6,-1,-1,-1,6,1]
private theorem k407_0 : ClosedSkeleton12 w407_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_1 : List Int := [-6,1,-6,1,-6,-1,6,-1,-1,-1,6,1]
private theorem k407_1 : ClosedSkeleton12 w407_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_2 : List Int := [-6,-6,1,-6,-6,-1,6,-1,-1,-1,6,1]
private theorem k407_2 : ClosedSkeleton12 w407_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_3 : List Int := [6,-1,-6,-1,6,-1,6,-1,-1,-1,6,1]
private theorem k407_3 : ClosedSkeleton12 w407_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_3 28 (by decide +kernel))
private def w407_4 : List Int := [6,-1,6,-1,6,-1,6,-1,-1,-1,6,1]
private theorem k407_4 : ClosedSkeleton12 w407_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_5 : List Int := [1,-6,-6,1,1,1,6,-1,-1,-1,6,1]
private theorem k407_5 : ClosedSkeleton12 w407_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_6 : List Int := [6,-1,-1,6,1,1,6,-1,-1,-1,6,1]
private theorem k407_6 : ClosedSkeleton12 w407_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_7 : List Int := [-6,1,-6,-1,-6,1,6,-1,-1,-1,6,1]
private theorem k407_7 : ClosedSkeleton12 w407_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_8 : List Int := [6,1,-6,1,-6,1,6,-1,-1,-1,6,1]
private theorem k407_8 : ClosedSkeleton12 w407_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w407_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_8 28 (by decide +kernel))
private def w407_9 : List Int := [-6,-1,-6,-1,6,1,6,-1,-1,-1,6,1]
private theorem k407_9 : ClosedSkeleton12 w407_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_10 : List Int := [-1,6,1,1,6,1,6,-1,-1,-1,6,1]
private theorem k407_10 : ClosedSkeleton12 w407_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_11 : List Int := [-6,-6,-6,-1,-1,6,6,-1,-1,-1,6,1]
private theorem k407_11 : ClosedSkeleton12 w407_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_12 : List Int := [6,6,6,-1,-1,6,6,-1,-1,-1,6,1]
private theorem k407_12 : ClosedSkeleton12 w407_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_13 : List Int := [-6,-1,-6,-6,-1,6,6,-1,-1,-1,6,1]
private theorem k407_13 : ClosedSkeleton12 w407_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_14 : List Int := [-1,-6,1,6,1,6,6,-1,-1,-1,6,1]
private theorem k407_14 : ClosedSkeleton12 w407_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w407_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w407_14 28 (by decide +kernel))
private def w407_15 : List Int := [1,6,6,-1,6,6,6,-1,-1,-1,6,1]
private theorem k407_15 : ClosedSkeleton12 w407_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_16 : List Int := [1,6,6,1,6,6,6,-1,-1,-1,6,1]
private theorem k407_16 : ClosedSkeleton12 w407_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w407_17 : List Int := [-1,-1,6,6,6,6,6,-1,-1,-1,6,1]
private theorem k407_17 : ClosedSkeleton12 w407_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket407 : List (List Int) := [w407_0,w407_1,w407_2,w407_3,w407_4,w407_5,w407_6,w407_7,w407_8,w407_9,w407_10,w407_11,w407_12,w407_13,w407_14,w407_15,w407_16,w407_17]
private theorem cov407 : dfaShardWords suffix407 6 = bucket407 := by decide +kernel
theorem close407 (v : List Int) (hv : v ∈ dfaShardWords suffix407 6) : ClosedSkeleton12 v := by
  rw [cov407] at hv
  simp only [bucket407,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k407_0
  · exact hv.symm ▸ k407_1
  · exact hv.symm ▸ k407_2
  · exact hv.symm ▸ k407_3
  · exact hv.symm ▸ k407_4
  · exact hv.symm ▸ k407_5
  · exact hv.symm ▸ k407_6
  · exact hv.symm ▸ k407_7
  · exact hv.symm ▸ k407_8
  · exact hv.symm ▸ k407_9
  · exact hv.symm ▸ k407_10
  · exact hv.symm ▸ k407_11
  · exact hv.symm ▸ k407_12
  · exact hv.symm ▸ k407_13
  · exact hv.symm ▸ k407_14
  · exact hv.symm ▸ k407_15
  · exact hv.symm ▸ k407_16
  · exact hv.symm ▸ k407_17
#print axioms close407
end AK3.Cost13.Batch
