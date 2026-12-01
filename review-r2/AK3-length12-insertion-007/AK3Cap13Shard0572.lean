import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix572 : List Int := [-6,-6,1,1,1,-6]
private def w572_0 : List Int := [6,-1,-6,1,-6,-1,-6,-6,1,1,1,-6]
private theorem k572_0 : ClosedSkeleton12 w572_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w572_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_0 28 (by decide +kernel))
private def w572_1 : List Int := [6,-1,6,1,-6,-1,-6,-6,1,1,1,-6]
private theorem k572_1 : ClosedSkeleton12 w572_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w572_2 : List Int := [-1,-6,-1,-1,6,-1,-6,-6,1,1,1,-6]
private theorem k572_2 : ClosedSkeleton12 w572_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_2 28 (by decide +kernel))
private def w572_3 : List Int := [6,1,6,-1,-6,1,-6,-6,1,1,1,-6]
private theorem k572_3 : ClosedSkeleton12 w572_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w572_4 : List Int := [1,-6,-1,-1,6,1,-6,-6,1,1,1,-6]
private theorem k572_4 : ClosedSkeleton12 w572_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w572_5 : List Int := [1,-6,1,1,6,1,-6,-6,1,1,1,-6]
private theorem k572_5 : ClosedSkeleton12 w572_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w572_6 : List Int := [-1,6,1,-6,-1,-6,-6,-6,1,1,1,-6]
private theorem k572_6 : ClosedSkeleton12 w572_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w572_7 : List Int := [-1,6,1,6,-1,-6,-6,-6,1,1,1,-6]
private theorem k572_7 : ClosedSkeleton12 w572_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_7 28 (by decide +kernel))
private def w572_8 : List Int := [1,6,-1,-6,1,-6,-6,-6,1,1,1,-6]
private theorem k572_8 : ClosedSkeleton12 w572_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w572_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w572_8 28 (by decide +kernel))
private def w572_9 : List Int := [6,6,1,1,-6,-6,-6,-6,1,1,1,-6]
private theorem k572_9 : ClosedSkeleton12 w572_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket572 : List (List Int) := [w572_0,w572_1,w572_2,w572_3,w572_4,w572_5,w572_6,w572_7,w572_8,w572_9]
private theorem cov572 : dfaShardWords suffix572 6 = bucket572 := by decide +kernel
theorem close572 (v : List Int) (hv : v ∈ dfaShardWords suffix572 6) : ClosedSkeleton12 v := by
  rw [cov572] at hv
  simp only [bucket572,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k572_0
  · exact hv.symm ▸ k572_1
  · exact hv.symm ▸ k572_2
  · exact hv.symm ▸ k572_3
  · exact hv.symm ▸ k572_4
  · exact hv.symm ▸ k572_5
  · exact hv.symm ▸ k572_6
  · exact hv.symm ▸ k572_7
  · exact hv.symm ▸ k572_8
  · exact hv.symm ▸ k572_9
#print axioms close572
end AK3.Cost13.Batch
