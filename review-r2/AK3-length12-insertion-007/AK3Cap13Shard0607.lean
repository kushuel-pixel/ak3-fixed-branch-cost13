import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix607 : List Int := [1,-6,1,-6,1,-6]
private def w607_0 : List Int := [-6,1,-6,1,1,1,1,-6,1,-6,1,-6]
private theorem k607_0 : ClosedSkeleton12 w607_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_1 : List Int := [-6,-6,1,-6,1,1,1,-6,1,-6,1,-6]
private theorem k607_1 : ClosedSkeleton12 w607_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w607_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_1 28 (by decide +kernel))
private def w607_2 : List Int := [1,1,6,-1,-6,1,1,-6,1,-6,1,-6]
private theorem k607_2 : ClosedSkeleton12 w607_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_3 : List Int := [1,6,-1,-6,-6,1,1,-6,1,-6,1,-6]
private theorem k607_3 : ClosedSkeleton12 w607_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_3 28 (by decide +kernel))
private def w607_4 : List Int := [-1,-1,6,-1,6,1,1,-6,1,-6,1,-6]
private theorem k607_4 : ClosedSkeleton12 w607_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_5 : List Int := [-1,6,-1,6,6,1,1,-6,1,-6,1,-6]
private theorem k607_5 : ClosedSkeleton12 w607_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_6 : List Int := [1,1,6,6,-1,-6,1,-6,1,-6,1,-6]
private theorem k607_6 : ClosedSkeleton12 w607_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_6 28 (by decide +kernel))
private def w607_7 : List Int := [-1,6,6,1,1,-6,1,-6,1,-6,1,-6]
private theorem k607_7 : ClosedSkeleton12 w607_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_8 : List Int := [-6,-6,-6,-6,1,-6,1,-6,1,-6,1,-6]
private theorem k607_8 : ClosedSkeleton12 w607_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_9 : List Int := [-6,1,6,-1,-6,-6,1,-6,1,-6,1,-6]
private theorem k607_9 : ClosedSkeleton12 w607_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w607_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_9 28 (by decide +kernel))
private def w607_10 : List Int := [-6,1,6,1,-6,-6,1,-6,1,-6,1,-6]
private theorem k607_10 : ClosedSkeleton12 w607_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_11 : List Int := [-6,-1,-1,6,-1,6,1,-6,1,-6,1,-6]
private theorem k607_11 : ClosedSkeleton12 w607_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_12 : List Int := [-6,-1,-1,6,1,6,1,-6,1,-6,1,-6]
private theorem k607_12 : ClosedSkeleton12 w607_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_13 : List Int := [-1,-6,1,1,6,6,1,-6,1,-6,1,-6]
private theorem k607_13 : ClosedSkeleton12 w607_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket607 : List (List Int) := [w607_0,w607_1,w607_2,w607_3,w607_4,w607_5,w607_6,w607_7,w607_8,w607_9,w607_10,w607_11,w607_12,w607_13]
private theorem cov607 : dfaShardWords suffix607 6 = bucket607 := by decide +kernel
theorem close607 (v : List Int) (hv : v ∈ dfaShardWords suffix607 6) : ClosedSkeleton12 v := by
  rw [cov607] at hv
  simp only [bucket607,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k607_0
  · exact hv.symm ▸ k607_1
  · exact hv.symm ▸ k607_2
  · exact hv.symm ▸ k607_3
  · exact hv.symm ▸ k607_4
  · exact hv.symm ▸ k607_5
  · exact hv.symm ▸ k607_6
  · exact hv.symm ▸ k607_7
  · exact hv.symm ▸ k607_8
  · exact hv.symm ▸ k607_9
  · exact hv.symm ▸ k607_10
  · exact hv.symm ▸ k607_11
  · exact hv.symm ▸ k607_12
  · exact hv.symm ▸ k607_13
#print axioms close607
end AK3.Cost13.Batch
