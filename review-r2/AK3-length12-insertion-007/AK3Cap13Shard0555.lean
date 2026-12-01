import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix555 : List Int := [-1,6,1,6,-1,-6]
private def w555_0 : List Int := [-1,-6,-6,-6,-1,-1,-1,6,1,6,-1,-6]
private theorem k555_0 : ClosedSkeleton12 w555_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_1 : List Int := [6,6,-1,6,-1,-1,-1,6,1,6,-1,-6]
private theorem k555_1 : ClosedSkeleton12 w555_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_2 : List Int := [-1,6,6,6,-1,-1,-1,6,1,6,-1,-6]
private theorem k555_2 : ClosedSkeleton12 w555_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_3 : List Int := [1,-6,-1,-6,-6,-1,-1,6,1,6,-1,-6]
private theorem k555_3 : ClosedSkeleton12 w555_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_4 : List Int := [1,-6,1,-6,-6,-1,-1,6,1,6,-1,-6]
private theorem k555_4 : ClosedSkeleton12 w555_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_5 : List Int := [-1,-1,-6,-1,6,-1,-1,6,1,6,-1,-6]
private theorem k555_5 : ClosedSkeleton12 w555_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_6 : List Int := [-1,-1,-6,1,6,-1,-1,6,1,6,-1,-6]
private theorem k555_6 : ClosedSkeleton12 w555_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_7 : List Int := [-6,-6,-1,-1,-1,-6,-1,6,1,6,-1,-6]
private theorem k555_7 : ClosedSkeleton12 w555_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_8 : List Int := [-6,-6,1,1,1,-6,-1,6,1,6,-1,-6]
private theorem k555_8 : ClosedSkeleton12 w555_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_9 : List Int := [6,1,1,-6,1,-6,-1,6,1,6,-1,-6]
private theorem k555_9 : ClosedSkeleton12 w555_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_10 : List Int := [6,1,1,6,1,-6,-1,6,1,6,-1,-6]
private theorem k555_10 : ClosedSkeleton12 w555_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_10 28 (by decide +kernel))
private def w555_11 : List Int := [-1,-6,-1,-1,-6,-6,-1,6,1,6,-1,-6]
private theorem k555_11 : ClosedSkeleton12 w555_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_12 : List Int := [-1,-1,-1,-6,-6,-6,-1,6,1,6,-1,-6]
private theorem k555_12 : ClosedSkeleton12 w555_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_13 : List Int := [1,1,1,-6,-6,-6,-1,6,1,6,-1,-6]
private theorem k555_13 : ClosedSkeleton12 w555_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_14 : List Int := [6,6,-1,-1,-1,6,-1,6,1,6,-1,-6]
private theorem k555_14 : ClosedSkeleton12 w555_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_15 : List Int := [-1,6,6,-1,-1,6,-1,6,1,6,-1,-6]
private theorem k555_15 : ClosedSkeleton12 w555_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_16 : List Int := [6,6,1,1,1,6,-1,6,1,6,-1,-6]
private theorem k555_16 : ClosedSkeleton12 w555_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_17 : List Int := [1,1,6,6,1,6,-1,6,1,6,-1,-6]
private theorem k555_17 : ClosedSkeleton12 w555_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_18 : List Int := [6,-1,-6,1,6,6,-1,6,1,6,-1,-6]
private theorem k555_18 : ClosedSkeleton12 w555_18 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w555_18 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_18 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w555_18 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_18 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w555_18 28 (by decide +kernel))
private def w555_19 : List Int := [6,-1,6,1,6,6,-1,6,1,6,-1,-6]
private theorem k555_19 : ClosedSkeleton12 w555_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_20 : List Int := [-1,-1,-1,6,6,6,-1,6,1,6,-1,-6]
private theorem k555_20 : ClosedSkeleton12 w555_20 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w555_21 : List Int := [1,1,1,6,6,6,-1,6,1,6,-1,-6]
private theorem k555_21 : ClosedSkeleton12 w555_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket555 : List (List Int) := [w555_0,w555_1,w555_2,w555_3,w555_4,w555_5,w555_6,w555_7,w555_8,w555_9,w555_10,w555_11,w555_12,w555_13,w555_14,w555_15,w555_16,w555_17,w555_18,w555_19,w555_20,w555_21]
private theorem cov555 : dfaShardWords suffix555 6 = bucket555 := by decide +kernel
theorem close555 (v : List Int) (hv : v ∈ dfaShardWords suffix555 6) : ClosedSkeleton12 v := by
  rw [cov555] at hv
  simp only [bucket555,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k555_0
  · exact hv.symm ▸ k555_1
  · exact hv.symm ▸ k555_2
  · exact hv.symm ▸ k555_3
  · exact hv.symm ▸ k555_4
  · exact hv.symm ▸ k555_5
  · exact hv.symm ▸ k555_6
  · exact hv.symm ▸ k555_7
  · exact hv.symm ▸ k555_8
  · exact hv.symm ▸ k555_9
  · exact hv.symm ▸ k555_10
  · exact hv.symm ▸ k555_11
  · exact hv.symm ▸ k555_12
  · exact hv.symm ▸ k555_13
  · exact hv.symm ▸ k555_14
  · exact hv.symm ▸ k555_15
  · exact hv.symm ▸ k555_16
  · exact hv.symm ▸ k555_17
  · exact hv.symm ▸ k555_18
  · exact hv.symm ▸ k555_19
  · exact hv.symm ▸ k555_20
  · exact hv.symm ▸ k555_21
#print axioms close555
end AK3.Cost13.Batch
