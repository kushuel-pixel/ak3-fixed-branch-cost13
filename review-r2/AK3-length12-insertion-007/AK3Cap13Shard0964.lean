import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix964 : List Int := [-6,-1,6,6,6,6]
private def w964_0 : List Int := [-6,-6,-6,-1,-1,-1,-6,-1,6,6,6,6]
private theorem k964_0 : ClosedSkeleton12 w964_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_1 : List Int := [6,6,6,-1,-1,-1,-6,-1,6,6,6,6]
private theorem k964_1 : ClosedSkeleton12 w964_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_2 : List Int := [-6,-1,-6,-6,-1,-1,-6,-1,6,6,6,6]
private theorem k964_2 : ClosedSkeleton12 w964_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_2 28 (by decide +kernel))
private def w964_3 : List Int := [-1,-1,-6,-6,-6,-1,-6,-1,6,6,6,6]
private theorem k964_3 : ClosedSkeleton12 w964_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_4 : List Int := [1,6,6,-1,6,-1,-6,-1,6,6,6,6]
private theorem k964_4 : ClosedSkeleton12 w964_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_5 : List Int := [1,6,6,1,6,-1,-6,-1,6,6,6,6]
private theorem k964_5 : ClosedSkeleton12 w964_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_6 : List Int := [-1,-1,6,6,6,-1,-6,-1,6,6,6,6]
private theorem k964_6 : ClosedSkeleton12 w964_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_7 : List Int := [-6,-6,-6,1,1,1,-6,-1,6,6,6,6]
private theorem k964_7 : ClosedSkeleton12 w964_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_7 28 (by decide +kernel))
private def w964_8 : List Int := [6,6,6,1,1,1,-6,-1,6,6,6,6]
private theorem k964_8 : ClosedSkeleton12 w964_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_9 : List Int := [1,-6,-1,6,1,1,-6,-1,6,6,6,6]
private theorem k964_9 : ClosedSkeleton12 w964_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w964_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_9 28 (by decide +kernel))
private def w964_10 : List Int := [1,-6,1,6,1,1,-6,-1,6,6,6,6]
private theorem k964_10 : ClosedSkeleton12 w964_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_11 : List Int := [-6,1,1,-6,-6,1,-6,-1,6,6,6,6]
private theorem k964_11 : ClosedSkeleton12 w964_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_12 : List Int := [1,1,-6,-6,-6,1,-6,-1,6,6,6,6]
private theorem k964_12 : ClosedSkeleton12 w964_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w964_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w964_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w964_12 28 (by decide +kernel))
private def w964_13 : List Int := [6,6,1,1,6,1,-6,-1,6,6,6,6]
private theorem k964_13 : ClosedSkeleton12 w964_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_14 : List Int := [1,1,6,6,6,1,-6,-1,6,6,6,6]
private theorem k964_14 : ClosedSkeleton12 w964_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_15 : List Int := [6,-1,-6,-1,-1,-6,-6,-1,6,6,6,6]
private theorem k964_15 : ClosedSkeleton12 w964_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_16 : List Int := [6,-1,6,-1,-1,-6,-6,-1,6,6,6,6]
private theorem k964_16 : ClosedSkeleton12 w964_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_17 : List Int := [-6,-6,-1,-6,1,-6,-6,-1,6,6,6,6]
private theorem k964_17 : ClosedSkeleton12 w964_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_18 : List Int := [-6,-6,-1,6,1,-6,-6,-1,6,6,6,6]
private theorem k964_18 : ClosedSkeleton12 w964_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_19 : List Int := [-6,-1,-1,-1,-6,-6,-6,-1,6,6,6,6]
private theorem k964_19 : ClosedSkeleton12 w964_19 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_20 : List Int := [-6,1,1,1,-6,-6,-6,-1,6,6,6,6]
private theorem k964_20 : ClosedSkeleton12 w964_20 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w964_21 : List Int := [1,1,-6,1,-6,-6,-6,-1,6,6,6,6]
private theorem k964_21 : ClosedSkeleton12 w964_21 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket964 : List (List Int) := [w964_0,w964_1,w964_2,w964_3,w964_4,w964_5,w964_6,w964_7,w964_8,w964_9,w964_10,w964_11,w964_12,w964_13,w964_14,w964_15,w964_16,w964_17,w964_18,w964_19,w964_20,w964_21]
private theorem cov964 : dfaShardWords suffix964 6 = bucket964 := by decide +kernel
theorem close964 (v : List Int) (hv : v ∈ dfaShardWords suffix964 6) : ClosedSkeleton12 v := by
  rw [cov964] at hv
  simp only [bucket964,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k964_0
  · exact hv.symm ▸ k964_1
  · exact hv.symm ▸ k964_2
  · exact hv.symm ▸ k964_3
  · exact hv.symm ▸ k964_4
  · exact hv.symm ▸ k964_5
  · exact hv.symm ▸ k964_6
  · exact hv.symm ▸ k964_7
  · exact hv.symm ▸ k964_8
  · exact hv.symm ▸ k964_9
  · exact hv.symm ▸ k964_10
  · exact hv.symm ▸ k964_11
  · exact hv.symm ▸ k964_12
  · exact hv.symm ▸ k964_13
  · exact hv.symm ▸ k964_14
  · exact hv.symm ▸ k964_15
  · exact hv.symm ▸ k964_16
  · exact hv.symm ▸ k964_17
  · exact hv.symm ▸ k964_18
  · exact hv.symm ▸ k964_19
  · exact hv.symm ▸ k964_20
  · exact hv.symm ▸ k964_21
#print axioms close964
end AK3.Cost13.Batch
