import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix776 : List Int := [6,-1,-6,-6,-1,6]
private def w776_0 : List Int := [6,1,-6,-1,-1,-1,6,-1,-6,-6,-1,6]
private theorem k776_0 : ClosedSkeleton12 w776_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_1 : List Int := [6,6,1,-6,-1,-1,6,-1,-6,-6,-1,6]
private theorem k776_1 : ClosedSkeleton12 w776_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_2 : List Int := [1,1,6,-1,-6,-1,6,-1,-6,-6,-1,6]
private theorem k776_2 : ClosedSkeleton12 w776_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_3 : List Int := [1,6,-1,-6,-6,-1,6,-1,-6,-6,-1,6]
private theorem k776_3 : ClosedSkeleton12 w776_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_4 : List Int := [-1,-1,6,-1,6,-1,6,-1,-6,-6,-1,6]
private theorem k776_4 : ClosedSkeleton12 w776_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_5 : List Int := [-1,6,-1,6,6,-1,6,-1,-6,-6,-1,6]
private theorem k776_5 : ClosedSkeleton12 w776_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_5 28 (by decide +kernel))
private def w776_6 : List Int := [6,1,-6,1,1,1,6,-1,-6,-6,-1,6]
private theorem k776_6 : ClosedSkeleton12 w776_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_7 : List Int := [1,1,-6,-1,-6,1,6,-1,-6,-6,-1,6]
private theorem k776_7 : ClosedSkeleton12 w776_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_7 28 (by decide +kernel))
private def w776_8 : List Int := [-1,-6,-1,6,6,1,6,-1,-6,-6,-1,6]
private theorem k776_8 : ClosedSkeleton12 w776_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_9 : List Int := [1,-6,-6,-1,-1,6,6,-1,-6,-6,-1,6]
private theorem k776_9 : ClosedSkeleton12 w776_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_10 : List Int := [-1,-1,-6,-6,1,6,6,-1,-6,-6,-1,6]
private theorem k776_10 : ClosedSkeleton12 w776_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w776_11 : List Int := [6,-1,-6,-1,6,6,6,-1,-6,-6,-1,6]
private theorem k776_11 : ClosedSkeleton12 w776_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w776_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w776_11 28 (by decide +kernel))
private def w776_12 : List Int := [6,-1,6,-1,6,6,6,-1,-6,-6,-1,6]
private theorem k776_12 : ClosedSkeleton12 w776_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket776 : List (List Int) := [w776_0,w776_1,w776_2,w776_3,w776_4,w776_5,w776_6,w776_7,w776_8,w776_9,w776_10,w776_11,w776_12]
private theorem cov776 : dfaShardWords suffix776 6 = bucket776 := by decide +kernel
theorem close776 (v : List Int) (hv : v ∈ dfaShardWords suffix776 6) : ClosedSkeleton12 v := by
  rw [cov776] at hv
  simp only [bucket776,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k776_0
  · exact hv.symm ▸ k776_1
  · exact hv.symm ▸ k776_2
  · exact hv.symm ▸ k776_3
  · exact hv.symm ▸ k776_4
  · exact hv.symm ▸ k776_5
  · exact hv.symm ▸ k776_6
  · exact hv.symm ▸ k776_7
  · exact hv.symm ▸ k776_8
  · exact hv.symm ▸ k776_9
  · exact hv.symm ▸ k776_10
  · exact hv.symm ▸ k776_11
  · exact hv.symm ▸ k776_12
#print axioms close776
end AK3.Cost13.Batch
