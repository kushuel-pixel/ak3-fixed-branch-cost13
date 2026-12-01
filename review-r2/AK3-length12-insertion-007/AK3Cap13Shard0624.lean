import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix624 : List Int := [-1,-6,-1,6,1,-6]
private def w624_0 : List Int := [6,-1,-1,-1,6,-1,-1,-6,-1,6,1,-6]
private theorem k624_0 : ClosedSkeleton12 w624_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w624_1 : List Int := [6,1,1,1,6,-1,-1,-6,-1,6,1,-6]
private theorem k624_1 : ClosedSkeleton12 w624_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w624_2 : List Int := [1,1,1,1,1,-6,-1,-6,-1,6,1,-6]
private theorem k624_2 : ClosedSkeleton12 w624_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w624_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w624_2 28 (by decide +kernel))
private def w624_3 : List Int := [6,6,-1,-6,-6,-6,-1,-6,-1,6,1,-6]
private theorem k624_3 : ClosedSkeleton12 w624_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w624_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 28 (by decide +kernel))
private def w624_4 : List Int := [6,6,-1,6,6,6,-1,-6,-1,6,1,-6]
private theorem k624_4 : ClosedSkeleton12 w624_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w624_5 : List Int := [-1,6,6,6,6,6,-1,-6,-1,6,1,-6]
private theorem k624_5 : ClosedSkeleton12 w624_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket624 : List (List Int) := [w624_0,w624_1,w624_2,w624_3,w624_4,w624_5]
private theorem cov624 : dfaShardWords suffix624 6 = bucket624 := by decide +kernel
theorem close624 (v : List Int) (hv : v ∈ dfaShardWords suffix624 6) : ClosedSkeleton12 v := by
  rw [cov624] at hv
  simp only [bucket624,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k624_0
  · exact hv.symm ▸ k624_1
  · exact hv.symm ▸ k624_2
  · exact hv.symm ▸ k624_3
  · exact hv.symm ▸ k624_4
  · exact hv.symm ▸ k624_5
#print axioms close624
end AK3.Cost13.Batch
