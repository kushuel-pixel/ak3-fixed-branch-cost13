import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix112 : List Int := [1,-6,1,1,-6,-1]
private def w112_0 : List Int := [-6,-6,1,6,1,1,1,-6,1,1,-6,-1]
private theorem k112_0 : ClosedSkeleton12 w112_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 28 (by decide +kernel))
private def w112_1 : List Int := [-1,6,-1,-6,-6,1,1,-6,1,1,-6,-1]
private theorem k112_1 : ClosedSkeleton12 w112_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_2 : List Int := [1,1,6,-1,6,1,1,-6,1,1,-6,-1]
private theorem k112_2 : ClosedSkeleton12 w112_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_3 : List Int := [1,6,6,-1,-1,-6,1,-6,1,1,-6,-1]
private theorem k112_3 : ClosedSkeleton12 w112_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_4 : List Int := [-1,-1,6,6,-1,-6,1,-6,1,1,-6,-1]
private theorem k112_4 : ClosedSkeleton12 w112_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_5 : List Int := [1,6,6,1,1,-6,1,-6,1,1,-6,-1]
private theorem k112_5 : ClosedSkeleton12 w112_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_6 : List Int := [-1,-1,6,6,1,-6,1,-6,1,1,-6,-1]
private theorem k112_6 : ClosedSkeleton12 w112_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_7 : List Int := [-6,-1,6,-1,-6,-6,1,-6,1,1,-6,-1]
private theorem k112_7 : ClosedSkeleton12 w112_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_8 : List Int := [1,-6,-6,-6,-6,-6,1,-6,1,1,-6,-1]
private theorem k112_8 : ClosedSkeleton12 w112_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w112_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 28 (by decide +kernel))
private def w112_9 : List Int := [-1,-1,-1,-1,-1,6,1,-6,1,1,-6,-1]
private theorem k112_9 : ClosedSkeleton12 w112_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_10 : List Int := [-6,1,1,6,-1,6,1,-6,1,1,-6,-1]
private theorem k112_10 : ClosedSkeleton12 w112_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_11 : List Int := [1,-6,-1,-1,6,6,1,-6,1,1,-6,-1]
private theorem k112_11 : ClosedSkeleton12 w112_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_12 : List Int := [1,-6,1,1,6,6,1,-6,1,1,-6,-1]
private theorem k112_12 : ClosedSkeleton12 w112_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_12 28 (by decide +kernel))
def bucket112 : List (List Int) := [w112_0,w112_1,w112_2,w112_3,w112_4,w112_5,w112_6,w112_7,w112_8,w112_9,w112_10,w112_11,w112_12]
private theorem cov112 : dfaShardWords suffix112 6 = bucket112 := by decide +kernel
theorem close112 (v : List Int) (hv : v ∈ dfaShardWords suffix112 6) : ClosedSkeleton12 v := by
  rw [cov112] at hv
  simp only [bucket112,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k112_0
  · exact hv.symm ▸ k112_1
  · exact hv.symm ▸ k112_2
  · exact hv.symm ▸ k112_3
  · exact hv.symm ▸ k112_4
  · exact hv.symm ▸ k112_5
  · exact hv.symm ▸ k112_6
  · exact hv.symm ▸ k112_7
  · exact hv.symm ▸ k112_8
  · exact hv.symm ▸ k112_9
  · exact hv.symm ▸ k112_10
  · exact hv.symm ▸ k112_11
  · exact hv.symm ▸ k112_12
#print axioms close112
end AK3.Cost13.Batch
