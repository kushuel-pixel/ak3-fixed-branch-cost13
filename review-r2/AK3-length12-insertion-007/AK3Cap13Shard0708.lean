import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix708 : List Int := [-1,6,-1,-6,-6,-6]
private def w708_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,6,-1,-6,-6,-6]
private theorem k708_0 : ClosedSkeleton12 w708_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,6,-1,-6,-6,-6]
private theorem k708_1 : ClosedSkeleton12 w708_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 28 (by decide +kernel))
private def w708_2 : List Int := [-6,1,6,-1,-1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_2 : ClosedSkeleton12 w708_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_3 : List Int := [6,6,1,6,-1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_3 : ClosedSkeleton12 w708_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_4 : List Int := [-6,1,6,1,1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_4 : ClosedSkeleton12 w708_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w708_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_4 28 (by decide +kernel))
private def w708_5 : List Int := [6,6,1,6,1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_5 : ClosedSkeleton12 w708_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w708_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_5 28 (by decide +kernel))
private def w708_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,6,-1,-6,-6,-6]
private theorem k708_6 : ClosedSkeleton12 w708_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_7 : List Int := [-6,-6,1,-6,-1,6,-1,6,-1,-6,-6,-6]
private theorem k708_7 : ClosedSkeleton12 w708_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_8 : List Int := [6,1,-6,1,1,6,-1,6,-1,-6,-6,-6]
private theorem k708_8 : ClosedSkeleton12 w708_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_9 : List Int := [-1,-6,-1,6,6,6,-1,6,-1,-6,-6,-6]
private theorem k708_9 : ClosedSkeleton12 w708_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w708_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_9 28 (by decide +kernel))
def bucket708 : List (List Int) := [w708_0,w708_1,w708_2,w708_3,w708_4,w708_5,w708_6,w708_7,w708_8,w708_9]
private theorem cov708 : dfaShardWords suffix708 6 = bucket708 := by decide +kernel
theorem close708 (v : List Int) (hv : v ∈ dfaShardWords suffix708 6) : ClosedSkeleton12 v := by
  rw [cov708] at hv
  simp only [bucket708,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k708_0
  · exact hv.symm ▸ k708_1
  · exact hv.symm ▸ k708_2
  · exact hv.symm ▸ k708_3
  · exact hv.symm ▸ k708_4
  · exact hv.symm ▸ k708_5
  · exact hv.symm ▸ k708_6
  · exact hv.symm ▸ k708_7
  · exact hv.symm ▸ k708_8
  · exact hv.symm ▸ k708_9
#print axioms close708
end AK3.Cost13.Batch
