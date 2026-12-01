import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix65 : List Int := [6,1,1,6,-1,-1]
private def w65_0 : List Int := [-6,-6,1,6,1,1,6,1,1,6,-1,-1]
private theorem k65_0 : ClosedSkeleton12 w65_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_1 : List Int := [-1,6,-1,-6,-6,1,6,1,1,6,-1,-1]
private theorem k65_1 : ClosedSkeleton12 w65_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_2 : List Int := [1,1,6,-1,6,1,6,1,1,6,-1,-1]
private theorem k65_2 : ClosedSkeleton12 w65_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_3 : List Int := [-1,-1,-1,-1,-1,6,6,1,1,6,-1,-1]
private theorem k65_3 : ClosedSkeleton12 w65_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_4 : List Int := [-6,1,1,6,-1,6,6,1,1,6,-1,-1]
private theorem k65_4 : ClosedSkeleton12 w65_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_5 : List Int := [1,-6,-1,-1,6,6,6,1,1,6,-1,-1]
private theorem k65_5 : ClosedSkeleton12 w65_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w65_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w65_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w65_5 28 (by decide +kernel))
private def w65_6 : List Int := [1,-6,1,1,6,6,6,1,1,6,-1,-1]
private theorem k65_6 : ClosedSkeleton12 w65_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w65_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w65_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_6 28 (by decide +kernel))
def bucket65 : List (List Int) := [w65_0,w65_1,w65_2,w65_3,w65_4,w65_5,w65_6]
private theorem cov65 : dfaShardWords suffix65 6 = bucket65 := by decide +kernel
theorem close65 (v : List Int) (hv : v ∈ dfaShardWords suffix65 6) : ClosedSkeleton12 v := by
  rw [cov65] at hv
  simp only [bucket65,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k65_0
  · exact hv.symm ▸ k65_1
  · exact hv.symm ▸ k65_2
  · exact hv.symm ▸ k65_3
  · exact hv.symm ▸ k65_4
  · exact hv.symm ▸ k65_5
  · exact hv.symm ▸ k65_6
#print axioms close65
end AK3.Cost13.Batch
