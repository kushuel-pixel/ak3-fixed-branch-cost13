import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix133 : List Int := [1,6,6,1,-6,-1]
private def w133_0 : List Int := [6,-1,-6,-6,1,1,1,6,6,1,-6,-1]
private theorem k133_0 : ClosedSkeleton12 w133_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w133_1 : List Int := [6,-1,6,6,1,1,1,6,6,1,-6,-1]
private theorem k133_1 : ClosedSkeleton12 w133_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w133_2 : List Int := [-1,6,6,1,-6,1,1,6,6,1,-6,-1]
private theorem k133_2 : ClosedSkeleton12 w133_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 28 (by decide +kernel))
private def w133_3 : List Int := [-6,-6,-6,-6,-6,1,1,6,6,1,-6,-1]
private theorem k133_3 : ClosedSkeleton12 w133_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 28 (by decide +kernel))
private def w133_4 : List Int := [-6,1,-6,-1,-1,6,1,6,6,1,-6,-1]
private theorem k133_4 : ClosedSkeleton12 w133_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w133_5 : List Int := [6,6,1,-6,1,6,1,6,6,1,-6,-1]
private theorem k133_5 : ClosedSkeleton12 w133_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w133_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_5 28 (by decide +kernel))
private def w133_6 : List Int := [-1,-1,6,1,6,6,1,6,6,1,-6,-1]
private theorem k133_6 : ClosedSkeleton12 w133_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket133 : List (List Int) := [w133_0,w133_1,w133_2,w133_3,w133_4,w133_5,w133_6]
private theorem cov133 : dfaShardWords suffix133 6 = bucket133 := by decide +kernel
theorem close133 (v : List Int) (hv : v ∈ dfaShardWords suffix133 6) : ClosedSkeleton12 v := by
  rw [cov133] at hv
  simp only [bucket133,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k133_0
  · exact hv.symm ▸ k133_1
  · exact hv.symm ▸ k133_2
  · exact hv.symm ▸ k133_3
  · exact hv.symm ▸ k133_4
  · exact hv.symm ▸ k133_5
  · exact hv.symm ▸ k133_6
#print axioms close133
end AK3.Cost13.Batch
