import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix127 : List Int := [-6,-1,6,1,-6,-1]
private def w127_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-1,6,1,-6,-1]
private theorem k127_0 : ClosedSkeleton12 w127_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w127_1 : List Int := [-6,1,6,6,6,-1,-6,-1,6,1,-6,-1]
private theorem k127_1 : ClosedSkeleton12 w127_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_1 28 (by decide +kernel))
private def w127_2 : List Int := [-1,-6,1,1,1,1,-6,-1,6,1,-6,-1]
private theorem k127_2 : ClosedSkeleton12 w127_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w127_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-1,6,1,-6,-1]
private theorem k127_3 : ClosedSkeleton12 w127_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_3 28 (by decide +kernel))
private def w127_4 : List Int := [6,6,6,-1,-6,1,-6,-1,6,1,-6,-1]
private theorem k127_4 : ClosedSkeleton12 w127_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_4 28 (by decide +kernel))
private def w127_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-1,6,1,-6,-1]
private theorem k127_5 : ClosedSkeleton12 w127_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w127_6 : List Int := [-6,-1,6,6,6,1,-6,-1,6,1,-6,-1]
private theorem k127_6 : ClosedSkeleton12 w127_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_6 28 (by decide +kernel))
private def w127_7 : List Int := [-6,1,1,6,1,-6,-6,-1,6,1,-6,-1]
private theorem k127_7 : ClosedSkeleton12 w127_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_7 28 (by decide +kernel))
private def w127_8 : List Int := [6,-1,-6,1,-6,-6,-6,-1,6,1,-6,-1]
private theorem k127_8 : ClosedSkeleton12 w127_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w127_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_8 28 (by decide +kernel))
private def w127_9 : List Int := [6,-1,6,1,-6,-6,-6,-1,6,1,-6,-1]
private theorem k127_9 : ClosedSkeleton12 w127_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w127_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w127_9 28 (by decide +kernel))
def bucket127 : List (List Int) := [w127_0,w127_1,w127_2,w127_3,w127_4,w127_5,w127_6,w127_7,w127_8,w127_9]
private theorem cov127 : dfaShardWords suffix127 6 = bucket127 := by decide +kernel
theorem close127 (v : List Int) (hv : v ∈ dfaShardWords suffix127 6) : ClosedSkeleton12 v := by
  rw [cov127] at hv
  simp only [bucket127,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k127_0
  · exact hv.symm ▸ k127_1
  · exact hv.symm ▸ k127_2
  · exact hv.symm ▸ k127_3
  · exact hv.symm ▸ k127_4
  · exact hv.symm ▸ k127_5
  · exact hv.symm ▸ k127_6
  · exact hv.symm ▸ k127_7
  · exact hv.symm ▸ k127_8
  · exact hv.symm ▸ k127_9
#print axioms close127
end AK3.Cost13.Batch
