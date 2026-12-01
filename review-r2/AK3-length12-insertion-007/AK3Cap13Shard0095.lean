import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix95 : List Int := [6,1,-6,-1,-6,-1]
private def w95_0 : List Int := [-1,-6,-6,-6,1,1,6,1,-6,-1,-6,-1]
private theorem k95_0 : ClosedSkeleton12 w95_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_1 : List Int := [6,6,-1,6,1,1,6,1,-6,-1,-6,-1]
private theorem k95_1 : ClosedSkeleton12 w95_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_2 : List Int := [-1,6,6,6,1,1,6,1,-6,-1,-6,-1]
private theorem k95_2 : ClosedSkeleton12 w95_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_3 : List Int := [6,-1,-1,-1,-6,1,6,1,-6,-1,-6,-1]
private theorem k95_3 : ClosedSkeleton12 w95_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_4 : List Int := [6,1,1,1,-6,1,6,1,-6,-1,-6,-1]
private theorem k95_4 : ClosedSkeleton12 w95_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_5 : List Int := [-1,-6,1,-6,-6,1,6,1,-6,-1,-6,-1]
private theorem k95_5 : ClosedSkeleton12 w95_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_5 28 (by decide +kernel))
private def w95_6 : List Int := [-6,-1,-1,-1,6,1,6,1,-6,-1,-6,-1]
private theorem k95_6 : ClosedSkeleton12 w95_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_7 : List Int := [-6,1,1,1,6,1,6,1,-6,-1,-6,-1]
private theorem k95_7 : ClosedSkeleton12 w95_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_8 : List Int := [1,1,-6,1,6,1,6,1,-6,-1,-6,-1]
private theorem k95_8 : ClosedSkeleton12 w95_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_9 : List Int := [1,6,6,-1,-1,6,6,1,-6,-1,-6,-1]
private theorem k95_9 : ClosedSkeleton12 w95_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_9 28 (by decide +kernel))
private def w95_10 : List Int := [-1,-1,6,6,-1,6,6,1,-6,-1,-6,-1]
private theorem k95_10 : ClosedSkeleton12 w95_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_10 28 (by decide +kernel))
private def w95_11 : List Int := [1,6,6,1,1,6,6,1,-6,-1,-6,-1]
private theorem k95_11 : ClosedSkeleton12 w95_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_12 : List Int := [-1,-1,6,6,1,6,6,1,-6,-1,-6,-1]
private theorem k95_12 : ClosedSkeleton12 w95_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_12 28 (by decide +kernel))
private def w95_13 : List Int := [6,1,6,-1,6,6,6,1,-6,-1,-6,-1]
private theorem k95_13 : ClosedSkeleton12 w95_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_13 28 (by decide +kernel))
def bucket95 : List (List Int) := [w95_0,w95_1,w95_2,w95_3,w95_4,w95_5,w95_6,w95_7,w95_8,w95_9,w95_10,w95_11,w95_12,w95_13]
private theorem cov95 : dfaShardWords suffix95 6 = bucket95 := by decide +kernel
theorem close95 (v : List Int) (hv : v ∈ dfaShardWords suffix95 6) : ClosedSkeleton12 v := by
  rw [cov95] at hv
  simp only [bucket95,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k95_0
  · exact hv.symm ▸ k95_1
  · exact hv.symm ▸ k95_2
  · exact hv.symm ▸ k95_3
  · exact hv.symm ▸ k95_4
  · exact hv.symm ▸ k95_5
  · exact hv.symm ▸ k95_6
  · exact hv.symm ▸ k95_7
  · exact hv.symm ▸ k95_8
  · exact hv.symm ▸ k95_9
  · exact hv.symm ▸ k95_10
  · exact hv.symm ▸ k95_11
  · exact hv.symm ▸ k95_12
  · exact hv.symm ▸ k95_13
#print axioms close95
end AK3.Cost13.Batch
