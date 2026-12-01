import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix940 : List Int := [-6,1,6,1,6,6]
private def w940_0 : List Int := [6,6,6,6,-1,-1,-6,1,6,1,6,6]
private theorem k940_0 : ClosedSkeleton12 w940_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,1,6,1,6,6]
private theorem k940_1 : ClosedSkeleton12 w940_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_2 : List Int := [-6,-6,-1,6,6,-1,-6,1,6,1,6,6]
private theorem k940_2 : ClosedSkeleton12 w940_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_3 : List Int := [-6,-6,1,1,1,1,-6,1,6,1,6,6]
private theorem k940_3 : ClosedSkeleton12 w940_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_4 : List Int := [6,1,1,-6,1,1,-6,1,6,1,6,6]
private theorem k940_4 : ClosedSkeleton12 w940_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w940_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w940_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_4 28 (by decide +kernel))
private def w940_5 : List Int := [6,1,1,6,1,1,-6,1,6,1,6,6]
private theorem k940_5 : ClosedSkeleton12 w940_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w940_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w940_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_5 28 (by decide +kernel))
private def w940_6 : List Int := [-1,-6,-1,-1,-6,1,-6,1,6,1,6,6]
private theorem k940_6 : ClosedSkeleton12 w940_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_7 : List Int := [-1,-1,-1,-6,-6,1,-6,1,6,1,6,6]
private theorem k940_7 : ClosedSkeleton12 w940_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_8 : List Int := [1,1,1,-6,-6,1,-6,1,6,1,6,6]
private theorem k940_8 : ClosedSkeleton12 w940_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_9 : List Int := [-6,-1,6,1,6,1,-6,1,6,1,6,6]
private theorem k940_9 : ClosedSkeleton12 w940_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_10 : List Int := [-1,-1,6,-1,-1,-6,-6,1,6,1,6,6]
private theorem k940_10 : ClosedSkeleton12 w940_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_11 : List Int := [-1,6,-1,6,-1,-6,-6,1,6,1,6,6]
private theorem k940_11 : ClosedSkeleton12 w940_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_12 : List Int := [1,-6,-1,-6,1,-6,-6,1,6,1,6,6]
private theorem k940_12 : ClosedSkeleton12 w940_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_13 : List Int := [1,-6,1,-6,1,-6,-6,1,6,1,6,6]
private theorem k940_13 : ClosedSkeleton12 w940_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_14 : List Int := [6,-1,-1,-6,-6,-6,-6,1,6,1,6,6]
private theorem k940_14 : ClosedSkeleton12 w940_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket940 : List (List Int) := [w940_0,w940_1,w940_2,w940_3,w940_4,w940_5,w940_6,w940_7,w940_8,w940_9,w940_10,w940_11,w940_12,w940_13,w940_14]
private theorem cov940 : dfaShardWords suffix940 6 = bucket940 := by decide +kernel
theorem close940 (v : List Int) (hv : v ∈ dfaShardWords suffix940 6) : ClosedSkeleton12 v := by
  rw [cov940] at hv
  simp only [bucket940,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k940_0
  · exact hv.symm ▸ k940_1
  · exact hv.symm ▸ k940_2
  · exact hv.symm ▸ k940_3
  · exact hv.symm ▸ k940_4
  · exact hv.symm ▸ k940_5
  · exact hv.symm ▸ k940_6
  · exact hv.symm ▸ k940_7
  · exact hv.symm ▸ k940_8
  · exact hv.symm ▸ k940_9
  · exact hv.symm ▸ k940_10
  · exact hv.symm ▸ k940_11
  · exact hv.symm ▸ k940_12
  · exact hv.symm ▸ k940_13
  · exact hv.symm ▸ k940_14
#print axioms close940
end AK3.Cost13.Batch
