import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix850 : List Int := [1,-6,1,-6,1,6]
private def w850_0 : List Int := [6,6,1,-6,1,1,1,-6,1,-6,1,6]
private theorem k850_0 : ClosedSkeleton12 w850_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_1 : List Int := [1,6,1,-6,-6,1,1,-6,1,-6,1,6]
private theorem k850_1 : ClosedSkeleton12 w850_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_2 : List Int := [-1,-1,6,1,6,1,1,-6,1,-6,1,6]
private theorem k850_2 : ClosedSkeleton12 w850_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_3 : List Int := [-6,1,1,-6,-1,-6,1,-6,1,-6,1,6]
private theorem k850_3 : ClosedSkeleton12 w850_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_4 : List Int := [1,1,-6,-6,-1,-6,1,-6,1,-6,1,6]
private theorem k850_4 : ClosedSkeleton12 w850_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_4 28 (by decide +kernel))
private def w850_5 : List Int := [-1,-6,-6,1,1,-6,1,-6,1,-6,1,6]
private theorem k850_5 : ClosedSkeleton12 w850_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_5 28 (by decide +kernel))
private def w850_6 : List Int := [1,6,1,1,-6,-6,1,-6,1,-6,1,6]
private theorem k850_6 : ClosedSkeleton12 w850_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_6 28 (by decide +kernel))
private def w850_7 : List Int := [6,1,6,1,-6,-6,1,-6,1,-6,1,6]
private theorem k850_7 : ClosedSkeleton12 w850_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_8 : List Int := [-1,-1,-6,-6,-1,6,1,-6,1,-6,1,6]
private theorem k850_8 : ClosedSkeleton12 w850_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_9 : List Int := [1,-6,-6,1,1,6,1,-6,1,-6,1,6]
private theorem k850_9 : ClosedSkeleton12 w850_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_10 : List Int := [6,-1,-1,6,1,6,1,-6,1,-6,1,6]
private theorem k850_10 : ClosedSkeleton12 w850_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_11 : List Int := [-6,-1,-6,-1,6,6,1,-6,1,-6,1,6]
private theorem k850_11 : ClosedSkeleton12 w850_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w850_12 : List Int := [-1,6,1,1,6,6,1,-6,1,-6,1,6]
private theorem k850_12 : ClosedSkeleton12 w850_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w850_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w850_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w850_12 28 (by decide +kernel))
def bucket850 : List (List Int) := [w850_0,w850_1,w850_2,w850_3,w850_4,w850_5,w850_6,w850_7,w850_8,w850_9,w850_10,w850_11,w850_12]
private theorem cov850 : dfaShardWords suffix850 6 = bucket850 := by decide +kernel
theorem close850 (v : List Int) (hv : v ∈ dfaShardWords suffix850 6) : ClosedSkeleton12 v := by
  rw [cov850] at hv
  simp only [bucket850,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k850_0
  · exact hv.symm ▸ k850_1
  · exact hv.symm ▸ k850_2
  · exact hv.symm ▸ k850_3
  · exact hv.symm ▸ k850_4
  · exact hv.symm ▸ k850_5
  · exact hv.symm ▸ k850_6
  · exact hv.symm ▸ k850_7
  · exact hv.symm ▸ k850_8
  · exact hv.symm ▸ k850_9
  · exact hv.symm ▸ k850_10
  · exact hv.symm ▸ k850_11
  · exact hv.symm ▸ k850_12
#print axioms close850
end AK3.Cost13.Batch
