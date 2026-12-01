import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix605 : List Int := [6,1,1,-6,1,-6]
private def w605_0 : List Int := [6,6,-1,-6,-6,-1,6,1,1,-6,1,-6]
private theorem k605_0 : ClosedSkeleton12 w605_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w605_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w605_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w605_0 28 (by decide +kernel))
private def w605_1 : List Int := [-6,1,1,6,1,1,6,1,1,-6,1,-6]
private theorem k605_1 : ClosedSkeleton12 w605_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_2 : List Int := [6,-1,-6,1,-6,1,6,1,1,-6,1,-6]
private theorem k605_2 : ClosedSkeleton12 w605_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_3 : List Int := [6,-1,6,1,-6,1,6,1,1,-6,1,-6]
private theorem k605_3 : ClosedSkeleton12 w605_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_4 : List Int := [-1,-6,-1,-1,6,1,6,1,1,-6,1,-6]
private theorem k605_4 : ClosedSkeleton12 w605_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_5 : List Int := [-1,-1,-6,-1,-1,6,6,1,1,-6,1,-6]
private theorem k605_5 : ClosedSkeleton12 w605_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w605_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 28 (by decide +kernel))
private def w605_6 : List Int := [-1,-1,-6,1,1,6,6,1,1,-6,1,-6]
private theorem k605_6 : ClosedSkeleton12 w605_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w605_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 28 (by decide +kernel))
def bucket605 : List (List Int) := [w605_0,w605_1,w605_2,w605_3,w605_4,w605_5,w605_6]
private theorem cov605 : dfaShardWords suffix605 6 = bucket605 := by decide +kernel
theorem close605 (v : List Int) (hv : v ∈ dfaShardWords suffix605 6) : ClosedSkeleton12 v := by
  rw [cov605] at hv
  simp only [bucket605,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k605_0
  · exact hv.symm ▸ k605_1
  · exact hv.symm ▸ k605_2
  · exact hv.symm ▸ k605_3
  · exact hv.symm ▸ k605_4
  · exact hv.symm ▸ k605_5
  · exact hv.symm ▸ k605_6
#print axioms close605
end AK3.Cost13.Batch
