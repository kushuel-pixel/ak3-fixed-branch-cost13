import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix575 : List Int := [6,6,1,1,1,-6]
private def w575_0 : List Int := [6,6,-1,-1,-1,-1,6,6,1,1,1,-6]
private theorem k575_0 : ClosedSkeleton12 w575_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_1 : List Int := [-1,6,6,-1,-1,-1,6,6,1,1,1,-6]
private theorem k575_1 : ClosedSkeleton12 w575_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_2 : List Int := [-6,-1,6,1,-6,-1,6,6,1,1,1,-6]
private theorem k575_2 : ClosedSkeleton12 w575_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_3 : List Int := [6,-1,-6,1,6,-1,6,6,1,1,1,-6]
private theorem k575_3 : ClosedSkeleton12 w575_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_4 : List Int := [6,-1,6,1,6,-1,6,6,1,1,1,-6]
private theorem k575_4 : ClosedSkeleton12 w575_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_5 : List Int := [-1,-1,-1,6,6,-1,6,6,1,1,1,-6]
private theorem k575_5 : ClosedSkeleton12 w575_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_5 28 (by decide +kernel))
private def w575_6 : List Int := [1,1,1,6,6,-1,6,6,1,1,1,-6]
private theorem k575_6 : ClosedSkeleton12 w575_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w575_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 28 (by decide +kernel))
private def w575_7 : List Int := [-1,6,6,1,1,1,6,6,1,1,1,-6]
private theorem k575_7 : ClosedSkeleton12 w575_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_8 : List Int := [-6,-6,-6,-6,1,1,6,6,1,1,1,-6]
private theorem k575_8 : ClosedSkeleton12 w575_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_9 : List Int := [-6,1,6,-1,-6,1,6,6,1,1,1,-6]
private theorem k575_9 : ClosedSkeleton12 w575_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_10 : List Int := [-6,1,6,1,-6,1,6,6,1,1,1,-6]
private theorem k575_10 : ClosedSkeleton12 w575_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_11 : List Int := [6,1,-6,-1,6,1,6,6,1,1,1,-6]
private theorem k575_11 : ClosedSkeleton12 w575_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w575_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_11 28 (by decide +kernel))
private def w575_12 : List Int := [-1,6,1,-6,-1,6,6,6,1,1,1,-6]
private theorem k575_12 : ClosedSkeleton12 w575_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_13 : List Int := [-1,6,1,6,-1,6,6,6,1,1,1,-6]
private theorem k575_13 : ClosedSkeleton12 w575_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_14 : List Int := [1,6,-1,-6,1,6,6,6,1,1,1,-6]
private theorem k575_14 : ClosedSkeleton12 w575_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_15 : List Int := [-1,-1,-1,-1,6,6,6,6,1,1,1,-6]
private theorem k575_15 : ClosedSkeleton12 w575_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_16 : List Int := [-6,1,1,6,6,6,6,6,1,1,1,-6]
private theorem k575_16 : ClosedSkeleton12 w575_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket575 : List (List Int) := [w575_0,w575_1,w575_2,w575_3,w575_4,w575_5,w575_6,w575_7,w575_8,w575_9,w575_10,w575_11,w575_12,w575_13,w575_14,w575_15,w575_16]
private theorem cov575 : dfaShardWords suffix575 6 = bucket575 := by decide +kernel
theorem close575 (v : List Int) (hv : v ∈ dfaShardWords suffix575 6) : ClosedSkeleton12 v := by
  rw [cov575] at hv
  simp only [bucket575,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k575_0
  · exact hv.symm ▸ k575_1
  · exact hv.symm ▸ k575_2
  · exact hv.symm ▸ k575_3
  · exact hv.symm ▸ k575_4
  · exact hv.symm ▸ k575_5
  · exact hv.symm ▸ k575_6
  · exact hv.symm ▸ k575_7
  · exact hv.symm ▸ k575_8
  · exact hv.symm ▸ k575_9
  · exact hv.symm ▸ k575_10
  · exact hv.symm ▸ k575_11
  · exact hv.symm ▸ k575_12
  · exact hv.symm ▸ k575_13
  · exact hv.symm ▸ k575_14
  · exact hv.symm ▸ k575_15
  · exact hv.symm ▸ k575_16
#print axioms close575
end AK3.Cost13.Batch
