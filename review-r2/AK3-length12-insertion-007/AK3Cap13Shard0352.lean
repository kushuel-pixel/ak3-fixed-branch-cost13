import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix352 : List Int := [-6,1,1,1,-6,1]
private def w352_0 : List Int := [1,6,6,-1,-1,-1,-6,1,1,1,-6,1]
private theorem k352_0 : ClosedSkeleton12 w352_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_1 : List Int := [-1,-1,6,6,-1,-1,-6,1,1,1,-6,1]
private theorem k352_1 : ClosedSkeleton12 w352_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_1 28 (by decide +kernel))
private def w352_2 : List Int := [-6,-1,6,-1,-6,-1,-6,1,1,1,-6,1]
private theorem k352_2 : ClosedSkeleton12 w352_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_3 : List Int := [1,-6,-6,-6,-6,-1,-6,1,1,1,-6,1]
private theorem k352_3 : ClosedSkeleton12 w352_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_4 : List Int := [6,1,6,-1,6,-1,-6,1,1,1,-6,1]
private theorem k352_4 : ClosedSkeleton12 w352_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_4 28 (by decide +kernel))
private def w352_5 : List Int := [1,6,6,1,1,1,-6,1,1,1,-6,1]
private theorem k352_5 : ClosedSkeleton12 w352_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_6 : List Int := [-1,-1,6,6,1,1,-6,1,1,1,-6,1]
private theorem k352_6 : ClosedSkeleton12 w352_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_7 : List Int := [-6,-1,6,-1,-6,1,-6,1,1,1,-6,1]
private theorem k352_7 : ClosedSkeleton12 w352_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_8 : List Int := [1,-6,-6,-6,-6,1,-6,1,1,1,-6,1]
private theorem k352_8 : ClosedSkeleton12 w352_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_9 : List Int := [6,1,6,-1,6,1,-6,1,1,1,-6,1]
private theorem k352_9 : ClosedSkeleton12 w352_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,1,1,1,-6,1]
private theorem k352_10 : ClosedSkeleton12 w352_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_10 28 (by decide +kernel))
private def w352_11 : List Int := [6,6,6,-1,-1,-6,-6,1,1,1,-6,1]
private theorem k352_11 : ClosedSkeleton12 w352_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,1,1,1,-6,1]
private theorem k352_12 : ClosedSkeleton12 w352_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_12 28 (by decide +kernel))
private def w352_13 : List Int := [-1,-6,1,6,1,-6,-6,1,1,1,-6,1]
private theorem k352_13 : ClosedSkeleton12 w352_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_13 28 (by decide +kernel))
private def w352_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,1,1,1,-6,1]
private theorem k352_14 : ClosedSkeleton12 w352_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket352 : List (List Int) := [w352_0,w352_1,w352_2,w352_3,w352_4,w352_5,w352_6,w352_7,w352_8,w352_9,w352_10,w352_11,w352_12,w352_13,w352_14]
private theorem cov352 : dfaShardWords suffix352 6 = bucket352 := by decide +kernel
theorem close352 (v : List Int) (hv : v ∈ dfaShardWords suffix352 6) : ClosedSkeleton12 v := by
  rw [cov352] at hv
  simp only [bucket352,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k352_0
  · exact hv.symm ▸ k352_1
  · exact hv.symm ▸ k352_2
  · exact hv.symm ▸ k352_3
  · exact hv.symm ▸ k352_4
  · exact hv.symm ▸ k352_5
  · exact hv.symm ▸ k352_6
  · exact hv.symm ▸ k352_7
  · exact hv.symm ▸ k352_8
  · exact hv.symm ▸ k352_9
  · exact hv.symm ▸ k352_10
  · exact hv.symm ▸ k352_11
  · exact hv.symm ▸ k352_12
  · exact hv.symm ▸ k352_13
  · exact hv.symm ▸ k352_14
#print axioms close352
end AK3.Cost13.Batch
