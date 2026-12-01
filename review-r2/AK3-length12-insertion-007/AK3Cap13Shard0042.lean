import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix42 : List Int := [-1,6,1,-6,-1,-1]
private def w42_0 : List Int := [1,1,6,-1,-1,-1,-1,6,1,-6,-1,-1]
private theorem k42_0 : ClosedSkeleton12 w42_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_1 : List Int := [1,6,-1,-6,-1,-1,-1,6,1,-6,-1,-1]
private theorem k42_1 : ClosedSkeleton12 w42_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_1 28 (by decide +kernel))
private def w42_2 : List Int := [-1,-6,-6,1,-6,-1,-1,6,1,-6,-1,-1]
private theorem k42_2 : ClosedSkeleton12 w42_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 28 (by decide +kernel))
private def w42_3 : List Int := [-1,-6,-6,1,6,-1,-1,6,1,-6,-1,-1]
private theorem k42_3 : ClosedSkeleton12 w42_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,6,1,-6,-1,-1]
private theorem k42_4 : ClosedSkeleton12 w42_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,6,1,-6,-1,-1]
private theorem k42_5 : ClosedSkeleton12 w42_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_6 : List Int := [1,1,1,-6,-1,-6,-1,6,1,-6,-1,-1]
private theorem k42_6 : ClosedSkeleton12 w42_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_7 : List Int := [-1,-6,1,1,1,-6,-1,6,1,-6,-1,-1]
private theorem k42_7 : ClosedSkeleton12 w42_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_7 28 (by decide +kernel))
private def w42_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,6,1,-6,-1,-1]
private theorem k42_8 : ClosedSkeleton12 w42_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_8 28 (by decide +kernel))
private def w42_9 : List Int := [6,6,6,-1,-6,-6,-1,6,1,-6,-1,-1]
private theorem k42_9 : ClosedSkeleton12 w42_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,6,1,-6,-1,-1]
private theorem k42_10 : ClosedSkeleton12 w42_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_11 : List Int := [1,-6,-6,-6,1,6,-1,6,1,-6,-1,-1]
private theorem k42_11 : ClosedSkeleton12 w42_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_12 : List Int := [1,6,6,6,1,6,-1,6,1,-6,-1,-1]
private theorem k42_12 : ClosedSkeleton12 w42_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_12 28 (by decide +kernel))
def bucket42 : List (List Int) := [w42_0,w42_1,w42_2,w42_3,w42_4,w42_5,w42_6,w42_7,w42_8,w42_9,w42_10,w42_11,w42_12]
private theorem cov42 : dfaShardWords suffix42 6 = bucket42 := by decide +kernel
theorem close42 (v : List Int) (hv : v ∈ dfaShardWords suffix42 6) : ClosedSkeleton12 v := by
  rw [cov42] at hv
  simp only [bucket42,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k42_0
  · exact hv.symm ▸ k42_1
  · exact hv.symm ▸ k42_2
  · exact hv.symm ▸ k42_3
  · exact hv.symm ▸ k42_4
  · exact hv.symm ▸ k42_5
  · exact hv.symm ▸ k42_6
  · exact hv.symm ▸ k42_7
  · exact hv.symm ▸ k42_8
  · exact hv.symm ▸ k42_9
  · exact hv.symm ▸ k42_10
  · exact hv.symm ▸ k42_11
  · exact hv.symm ▸ k42_12
#print axioms close42
end AK3.Cost13.Batch
