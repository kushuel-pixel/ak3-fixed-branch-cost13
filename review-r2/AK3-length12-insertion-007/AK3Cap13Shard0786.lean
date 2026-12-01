import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix786 : List Int := [-1,-6,-1,6,-1,6]
private def w786_0 : List Int := [1,6,-1,-1,-1,-1,-1,-6,-1,6,-1,6]
private theorem k786_0 : ClosedSkeleton12 w786_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_1 : List Int := [-6,-6,1,6,-1,-1,-1,-6,-1,6,-1,6]
private theorem k786_1 : ClosedSkeleton12 w786_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_1 28 (by decide +kernel))
private def w786_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,-6,-1,6,-1,6]
private theorem k786_2 : ClosedSkeleton12 w786_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_3 : List Int := [-1,-1,-6,1,-6,-1,-1,-6,-1,6,-1,6]
private theorem k786_3 : ClosedSkeleton12 w786_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_4 : List Int := [-6,-6,-6,1,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_4 : ClosedSkeleton12 w786_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_5 : List Int := [6,6,6,1,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_5 : ClosedSkeleton12 w786_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_6 : List Int := [1,-6,-1,6,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_6 : ClosedSkeleton12 w786_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_7 : List Int := [1,-6,1,6,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_7 : ClosedSkeleton12 w786_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,-6,-1,6,-1,6]
private theorem k786_8 : ClosedSkeleton12 w786_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_9 : List Int := [6,-1,-1,-6,1,-6,-1,-6,-1,6,-1,6]
private theorem k786_9 : ClosedSkeleton12 w786_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,-6,-1,6,-1,6]
private theorem k786_10 : ClosedSkeleton12 w786_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_11 : List Int := [-1,6,1,1,-6,-6,-1,-6,-1,6,-1,6]
private theorem k786_11 : ClosedSkeleton12 w786_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_12 : List Int := [-6,1,1,-6,-1,6,-1,-6,-1,6,-1,6]
private theorem k786_12 : ClosedSkeleton12 w786_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_13 : List Int := [1,1,-6,-6,-1,6,-1,-6,-1,6,-1,6]
private theorem k786_13 : ClosedSkeleton12 w786_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_14 : List Int := [-1,-6,-6,1,1,6,-1,-6,-1,6,-1,6]
private theorem k786_14 : ClosedSkeleton12 w786_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w786_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_14 28 (by decide +kernel))
private def w786_15 : List Int := [-6,1,-6,-1,6,6,-1,-6,-1,6,-1,6]
private theorem k786_15 : ClosedSkeleton12 w786_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_16 : List Int := [6,1,-6,1,6,6,-1,-6,-1,6,-1,6]
private theorem k786_16 : ClosedSkeleton12 w786_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket786 : List (List Int) := [w786_0,w786_1,w786_2,w786_3,w786_4,w786_5,w786_6,w786_7,w786_8,w786_9,w786_10,w786_11,w786_12,w786_13,w786_14,w786_15,w786_16]
private theorem cov786 : dfaShardWords suffix786 6 = bucket786 := by decide +kernel
theorem close786 (v : List Int) (hv : v ∈ dfaShardWords suffix786 6) : ClosedSkeleton12 v := by
  rw [cov786] at hv
  simp only [bucket786,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k786_0
  · exact hv.symm ▸ k786_1
  · exact hv.symm ▸ k786_2
  · exact hv.symm ▸ k786_3
  · exact hv.symm ▸ k786_4
  · exact hv.symm ▸ k786_5
  · exact hv.symm ▸ k786_6
  · exact hv.symm ▸ k786_7
  · exact hv.symm ▸ k786_8
  · exact hv.symm ▸ k786_9
  · exact hv.symm ▸ k786_10
  · exact hv.symm ▸ k786_11
  · exact hv.symm ▸ k786_12
  · exact hv.symm ▸ k786_13
  · exact hv.symm ▸ k786_14
  · exact hv.symm ▸ k786_15
  · exact hv.symm ▸ k786_16
#print axioms close786
end AK3.Cost13.Batch
