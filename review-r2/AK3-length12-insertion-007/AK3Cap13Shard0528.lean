import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix528 : List Int := [-1,6,1,-6,-1,-6]
private def w528_0 : List Int := [-1,-6,-6,-6,-1,-1,-1,6,1,-6,-1,-6]
private theorem k528_0 : ClosedSkeleton12 w528_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_1 : List Int := [6,6,-1,6,-1,-1,-1,6,1,-6,-1,-6]
private theorem k528_1 : ClosedSkeleton12 w528_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_2 : List Int := [-1,6,6,6,-1,-1,-1,6,1,-6,-1,-6]
private theorem k528_2 : ClosedSkeleton12 w528_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_3 : List Int := [1,-6,-1,-6,-6,-1,-1,6,1,-6,-1,-6]
private theorem k528_3 : ClosedSkeleton12 w528_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w528_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_3 28 (by decide +kernel))
private def w528_4 : List Int := [1,-6,1,-6,-6,-1,-1,6,1,-6,-1,-6]
private theorem k528_4 : ClosedSkeleton12 w528_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_5 : List Int := [-1,-1,-6,-1,6,-1,-1,6,1,-6,-1,-6]
private theorem k528_5 : ClosedSkeleton12 w528_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_6 : List Int := [-1,-1,-6,1,6,-1,-1,6,1,-6,-1,-6]
private theorem k528_6 : ClosedSkeleton12 w528_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_7 : List Int := [-6,-6,-1,-1,-1,-6,-1,6,1,-6,-1,-6]
private theorem k528_7 : ClosedSkeleton12 w528_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_8 : List Int := [-6,-6,1,1,1,-6,-1,6,1,-6,-1,-6]
private theorem k528_8 : ClosedSkeleton12 w528_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_9 : List Int := [6,1,1,-6,1,-6,-1,6,1,-6,-1,-6]
private theorem k528_9 : ClosedSkeleton12 w528_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w528_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w528_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w528_9 28 (by decide +kernel))
private def w528_10 : List Int := [6,1,1,6,1,-6,-1,6,1,-6,-1,-6]
private theorem k528_10 : ClosedSkeleton12 w528_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_11 : List Int := [-1,-6,-1,-1,-6,-6,-1,6,1,-6,-1,-6]
private theorem k528_11 : ClosedSkeleton12 w528_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_12 : List Int := [-1,-1,-1,-6,-6,-6,-1,6,1,-6,-1,-6]
private theorem k528_12 : ClosedSkeleton12 w528_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_13 : List Int := [1,1,1,-6,-6,-6,-1,6,1,-6,-1,-6]
private theorem k528_13 : ClosedSkeleton12 w528_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_14 : List Int := [6,6,-1,-1,-1,6,-1,6,1,-6,-1,-6]
private theorem k528_14 : ClosedSkeleton12 w528_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_15 : List Int := [-1,6,6,-1,-1,6,-1,6,1,-6,-1,-6]
private theorem k528_15 : ClosedSkeleton12 w528_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_16 : List Int := [6,6,1,1,1,6,-1,6,1,-6,-1,-6]
private theorem k528_16 : ClosedSkeleton12 w528_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_17 : List Int := [1,1,6,6,1,6,-1,6,1,-6,-1,-6]
private theorem k528_17 : ClosedSkeleton12 w528_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_18 : List Int := [6,-1,-6,1,6,6,-1,6,1,-6,-1,-6]
private theorem k528_18 : ClosedSkeleton12 w528_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_19 : List Int := [6,-1,6,1,6,6,-1,6,1,-6,-1,-6]
private theorem k528_19 : ClosedSkeleton12 w528_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_20 : List Int := [-1,-1,-1,6,6,6,-1,6,1,-6,-1,-6]
private theorem k528_20 : ClosedSkeleton12 w528_20 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w528_21 : List Int := [1,1,1,6,6,6,-1,6,1,-6,-1,-6]
private theorem k528_21 : ClosedSkeleton12 w528_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket528 : List (List Int) := [w528_0,w528_1,w528_2,w528_3,w528_4,w528_5,w528_6,w528_7,w528_8,w528_9,w528_10,w528_11,w528_12,w528_13,w528_14,w528_15,w528_16,w528_17,w528_18,w528_19,w528_20,w528_21]
private theorem cov528 : dfaShardWords suffix528 6 = bucket528 := by decide +kernel
theorem close528 (v : List Int) (hv : v ∈ dfaShardWords suffix528 6) : ClosedSkeleton12 v := by
  rw [cov528] at hv
  simp only [bucket528,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k528_0
  · exact hv.symm ▸ k528_1
  · exact hv.symm ▸ k528_2
  · exact hv.symm ▸ k528_3
  · exact hv.symm ▸ k528_4
  · exact hv.symm ▸ k528_5
  · exact hv.symm ▸ k528_6
  · exact hv.symm ▸ k528_7
  · exact hv.symm ▸ k528_8
  · exact hv.symm ▸ k528_9
  · exact hv.symm ▸ k528_10
  · exact hv.symm ▸ k528_11
  · exact hv.symm ▸ k528_12
  · exact hv.symm ▸ k528_13
  · exact hv.symm ▸ k528_14
  · exact hv.symm ▸ k528_15
  · exact hv.symm ▸ k528_16
  · exact hv.symm ▸ k528_17
  · exact hv.symm ▸ k528_18
  · exact hv.symm ▸ k528_19
  · exact hv.symm ▸ k528_20
  · exact hv.symm ▸ k528_21
#print axioms close528
end AK3.Cost13.Batch
