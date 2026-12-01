import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix398 : List Int := [6,-1,-6,-6,-6,1]
private def w398_0 : List Int := [6,6,-1,-1,-1,-1,6,-1,-6,-6,-6,1]
private theorem k398_0 : ClosedSkeleton12 w398_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_1 : List Int := [-1,6,6,-1,-1,-1,6,-1,-6,-6,-6,1]
private theorem k398_1 : ClosedSkeleton12 w398_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_2 : List Int := [-6,-1,6,1,-6,-1,6,-1,-6,-6,-6,1]
private theorem k398_2 : ClosedSkeleton12 w398_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_3 : List Int := [6,-1,-6,1,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_3 : ClosedSkeleton12 w398_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_4 : List Int := [6,-1,6,1,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_4 : ClosedSkeleton12 w398_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_5 : List Int := [-1,-1,-1,6,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_5 : ClosedSkeleton12 w398_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w398_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_5 28 (by decide +kernel))
private def w398_6 : List Int := [1,1,1,6,6,-1,6,-1,-6,-6,-6,1]
private theorem k398_6 : ClosedSkeleton12 w398_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_7 : List Int := [-1,6,6,1,1,1,6,-1,-6,-6,-6,1]
private theorem k398_7 : ClosedSkeleton12 w398_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_8 : List Int := [-6,-6,-6,-6,1,1,6,-1,-6,-6,-6,1]
private theorem k398_8 : ClosedSkeleton12 w398_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_9 : List Int := [-6,1,6,-1,-6,1,6,-1,-6,-6,-6,1]
private theorem k398_9 : ClosedSkeleton12 w398_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_10 : List Int := [-6,1,6,1,-6,1,6,-1,-6,-6,-6,1]
private theorem k398_10 : ClosedSkeleton12 w398_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_11 : List Int := [6,1,-6,-1,6,1,6,-1,-6,-6,-6,1]
private theorem k398_11 : ClosedSkeleton12 w398_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_12 : List Int := [-1,6,1,-6,-1,6,6,-1,-6,-6,-6,1]
private theorem k398_12 : ClosedSkeleton12 w398_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_13 : List Int := [-1,6,1,6,-1,6,6,-1,-6,-6,-6,1]
private theorem k398_13 : ClosedSkeleton12 w398_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_14 : List Int := [1,6,-1,-6,1,6,6,-1,-6,-6,-6,1]
private theorem k398_14 : ClosedSkeleton12 w398_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w398_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w398_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w398_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w398_14 28 (by decide +kernel))
private def w398_15 : List Int := [-1,-1,-1,-1,6,6,6,-1,-6,-6,-6,1]
private theorem k398_15 : ClosedSkeleton12 w398_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w398_16 : List Int := [-6,1,1,6,6,6,6,-1,-6,-6,-6,1]
private theorem k398_16 : ClosedSkeleton12 w398_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket398 : List (List Int) := [w398_0,w398_1,w398_2,w398_3,w398_4,w398_5,w398_6,w398_7,w398_8,w398_9,w398_10,w398_11,w398_12,w398_13,w398_14,w398_15,w398_16]
private theorem cov398 : dfaShardWords suffix398 6 = bucket398 := by decide +kernel
theorem close398 (v : List Int) (hv : v ∈ dfaShardWords suffix398 6) : ClosedSkeleton12 v := by
  rw [cov398] at hv
  simp only [bucket398,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k398_0
  · exact hv.symm ▸ k398_1
  · exact hv.symm ▸ k398_2
  · exact hv.symm ▸ k398_3
  · exact hv.symm ▸ k398_4
  · exact hv.symm ▸ k398_5
  · exact hv.symm ▸ k398_6
  · exact hv.symm ▸ k398_7
  · exact hv.symm ▸ k398_8
  · exact hv.symm ▸ k398_9
  · exact hv.symm ▸ k398_10
  · exact hv.symm ▸ k398_11
  · exact hv.symm ▸ k398_12
  · exact hv.symm ▸ k398_13
  · exact hv.symm ▸ k398_14
  · exact hv.symm ▸ k398_15
  · exact hv.symm ▸ k398_16
#print axioms close398
end AK3.Cost13.Batch
