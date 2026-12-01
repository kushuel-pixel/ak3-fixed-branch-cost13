import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix538 : List Int := [1,-6,-6,-6,-1,-6]
private def w538_0 : List Int := [1,1,6,1,1,1,1,-6,-6,-6,-1,-6]
private theorem k538_0 : ClosedSkeleton12 w538_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_0 28 (by decide +kernel))
private def w538_1 : List Int := [-1,6,1,-6,1,1,1,-6,-6,-6,-1,-6]
private theorem k538_1 : ClosedSkeleton12 w538_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_2 : List Int := [-1,6,1,6,1,1,1,-6,-6,-6,-1,-6]
private theorem k538_2 : ClosedSkeleton12 w538_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_3 : List Int := [1,-6,-6,-1,-6,1,1,-6,-6,-6,-1,-6]
private theorem k538_3 : ClosedSkeleton12 w538_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_4 : List Int := [-1,-6,-1,-1,-1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_4 : ClosedSkeleton12 w538_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_5 : List Int := [-1,-1,-1,-6,-1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_5 : ClosedSkeleton12 w538_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_6 : List Int := [1,1,1,-6,-1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_6 : ClosedSkeleton12 w538_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w538_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_6 28 (by decide +kernel))
private def w538_7 : List Int := [-1,-6,1,1,1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_7 : ClosedSkeleton12 w538_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_8 : List Int := [-6,-6,-6,-1,-6,-6,1,-6,-6,-6,-1,-6]
private theorem k538_8 : ClosedSkeleton12 w538_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_9 : List Int := [6,6,6,-1,-6,-6,1,-6,-6,-6,-1,-6]
private theorem k538_9 : ClosedSkeleton12 w538_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_10 : List Int := [-6,-1,-6,-6,-6,-6,1,-6,-6,-6,-1,-6]
private theorem k538_10 : ClosedSkeleton12 w538_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_10 28 (by decide +kernel))
private def w538_11 : List Int := [1,-6,-6,-6,1,6,1,-6,-6,-6,-1,-6]
private theorem k538_11 : ClosedSkeleton12 w538_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_12 : List Int := [1,6,6,6,1,6,1,-6,-6,-6,-1,-6]
private theorem k538_12 : ClosedSkeleton12 w538_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_12 28 (by decide +kernel))
def bucket538 : List (List Int) := [w538_0,w538_1,w538_2,w538_3,w538_4,w538_5,w538_6,w538_7,w538_8,w538_9,w538_10,w538_11,w538_12]
private theorem cov538 : dfaShardWords suffix538 6 = bucket538 := by decide +kernel
theorem close538 (v : List Int) (hv : v ∈ dfaShardWords suffix538 6) : ClosedSkeleton12 v := by
  rw [cov538] at hv
  simp only [bucket538,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k538_0
  · exact hv.symm ▸ k538_1
  · exact hv.symm ▸ k538_2
  · exact hv.symm ▸ k538_3
  · exact hv.symm ▸ k538_4
  · exact hv.symm ▸ k538_5
  · exact hv.symm ▸ k538_6
  · exact hv.symm ▸ k538_7
  · exact hv.symm ▸ k538_8
  · exact hv.symm ▸ k538_9
  · exact hv.symm ▸ k538_10
  · exact hv.symm ▸ k538_11
  · exact hv.symm ▸ k538_12
#print axioms close538
end AK3.Cost13.Batch
