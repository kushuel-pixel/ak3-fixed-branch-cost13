import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix673 : List Int := [1,6,6,-1,-6,-6]
private def w673_0 : List Int := [-6,-1,6,1,1,1,1,6,6,-1,-6,-6]
private theorem k673_0 : ClosedSkeleton12 w673_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_0 28 (by decide +kernel))
private def w673_1 : List Int := [1,-6,-1,-6,-6,1,1,6,6,-1,-6,-6]
private theorem k673_1 : ClosedSkeleton12 w673_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w673_2 : List Int := [1,-6,1,-6,-6,1,1,6,6,-1,-6,-6]
private theorem k673_2 : ClosedSkeleton12 w673_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w673_3 : List Int := [-1,-1,-6,-1,6,1,1,6,6,-1,-6,-6]
private theorem k673_3 : ClosedSkeleton12 w673_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_3 28 (by decide +kernel))
private def w673_4 : List Int := [-1,-1,-6,1,6,1,1,6,6,-1,-6,-6]
private theorem k673_4 : ClosedSkeleton12 w673_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w673_5 : List Int := [-6,-6,-6,-6,-1,6,1,6,6,-1,-6,-6]
private theorem k673_5 : ClosedSkeleton12 w673_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w673_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 28 (by decide +kernel))
def bucket673 : List (List Int) := [w673_0,w673_1,w673_2,w673_3,w673_4,w673_5]
private theorem cov673 : dfaShardWords suffix673 6 = bucket673 := by decide +kernel
theorem close673 (v : List Int) (hv : v ∈ dfaShardWords suffix673 6) : ClosedSkeleton12 v := by
  rw [cov673] at hv
  simp only [bucket673,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k673_0
  · exact hv.symm ▸ k673_1
  · exact hv.symm ▸ k673_2
  · exact hv.symm ▸ k673_3
  · exact hv.symm ▸ k673_4
  · exact hv.symm ▸ k673_5
#print axioms close673
end AK3.Cost13.Batch
