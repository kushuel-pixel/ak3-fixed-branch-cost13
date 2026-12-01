import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix58 : List Int := [1,-6,-1,6,-1,-1]
private def w58_0 : List Int := [-6,-6,-6,1,1,1,1,-6,-1,6,-1,-1]
private theorem k58_0 : ClosedSkeleton12 w58_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 28 (by decide +kernel))
private def w58_1 : List Int := [6,6,6,1,1,1,1,-6,-1,6,-1,-1]
private theorem k58_1 : ClosedSkeleton12 w58_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w58_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_1 28 (by decide +kernel))
private def w58_2 : List Int := [1,-6,-1,6,1,1,1,-6,-1,6,-1,-1]
private theorem k58_2 : ClosedSkeleton12 w58_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_3 : List Int := [1,-6,1,6,1,1,1,-6,-1,6,-1,-1]
private theorem k58_3 : ClosedSkeleton12 w58_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_4 : List Int := [-6,1,1,-6,-6,1,1,-6,-1,6,-1,-1]
private theorem k58_4 : ClosedSkeleton12 w58_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_5 : List Int := [1,1,-6,-6,-6,1,1,-6,-1,6,-1,-1]
private theorem k58_5 : ClosedSkeleton12 w58_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w58_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_5 28 (by decide +kernel))
private def w58_6 : List Int := [6,6,1,1,6,1,1,-6,-1,6,-1,-1]
private theorem k58_6 : ClosedSkeleton12 w58_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w58_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 28 (by decide +kernel))
private def w58_7 : List Int := [1,1,6,6,6,1,1,-6,-1,6,-1,-1]
private theorem k58_7 : ClosedSkeleton12 w58_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_8 : List Int := [6,-1,-6,-1,-1,-6,1,-6,-1,6,-1,-1]
private theorem k58_8 : ClosedSkeleton12 w58_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_9 : List Int := [6,-1,6,-1,-1,-6,1,-6,-1,6,-1,-1]
private theorem k58_9 : ClosedSkeleton12 w58_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_10 : List Int := [-6,-6,-1,-6,1,-6,1,-6,-1,6,-1,-1]
private theorem k58_10 : ClosedSkeleton12 w58_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_11 : List Int := [-6,-6,-1,6,1,-6,1,-6,-1,6,-1,-1]
private theorem k58_11 : ClosedSkeleton12 w58_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_12 : List Int := [-6,-1,-1,-1,-6,-6,1,-6,-1,6,-1,-1]
private theorem k58_12 : ClosedSkeleton12 w58_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_13 : List Int := [-6,1,1,1,-6,-6,1,-6,-1,6,-1,-1]
private theorem k58_13 : ClosedSkeleton12 w58_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_14 : List Int := [1,1,-6,1,-6,-6,1,-6,-1,6,-1,-1]
private theorem k58_14 : ClosedSkeleton12 w58_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_15 : List Int := [6,-1,-1,-1,6,6,1,-6,-1,6,-1,-1]
private theorem k58_15 : ClosedSkeleton12 w58_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_16 : List Int := [6,1,1,1,6,6,1,-6,-1,6,-1,-1]
private theorem k58_16 : ClosedSkeleton12 w58_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 28 (by decide +kernel))
def bucket58 : List (List Int) := [w58_0,w58_1,w58_2,w58_3,w58_4,w58_5,w58_6,w58_7,w58_8,w58_9,w58_10,w58_11,w58_12,w58_13,w58_14,w58_15,w58_16]
private theorem cov58 : dfaShardWords suffix58 6 = bucket58 := by decide +kernel
theorem close58 (v : List Int) (hv : v ∈ dfaShardWords suffix58 6) : ClosedSkeleton12 v := by
  rw [cov58] at hv
  simp only [bucket58,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k58_0
  · exact hv.symm ▸ k58_1
  · exact hv.symm ▸ k58_2
  · exact hv.symm ▸ k58_3
  · exact hv.symm ▸ k58_4
  · exact hv.symm ▸ k58_5
  · exact hv.symm ▸ k58_6
  · exact hv.symm ▸ k58_7
  · exact hv.symm ▸ k58_8
  · exact hv.symm ▸ k58_9
  · exact hv.symm ▸ k58_10
  · exact hv.symm ▸ k58_11
  · exact hv.symm ▸ k58_12
  · exact hv.symm ▸ k58_13
  · exact hv.symm ▸ k58_14
  · exact hv.symm ▸ k58_15
  · exact hv.symm ▸ k58_16
#print axioms close58
end AK3.Cost13.Batch
