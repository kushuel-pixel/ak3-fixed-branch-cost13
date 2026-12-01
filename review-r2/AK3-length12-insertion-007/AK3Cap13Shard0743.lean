import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix743 : List Int := [6,1,-6,-1,-1,6]
private def w743_0 : List Int := [-6,-1,-1,-1,-1,-1,6,1,-6,-1,-1,6]
private theorem k743_0 : ClosedSkeleton12 w743_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w743_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w743_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w743_0 28 (by decide +kernel))
private def w743_1 : List Int := [-1,-1,-1,-1,-6,-1,6,1,-6,-1,-1,6]
private theorem k743_1 : ClosedSkeleton12 w743_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w743_2 : List Int := [6,6,6,6,6,1,6,1,-6,-1,-1,6]
private theorem k743_2 : ClosedSkeleton12 w743_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w743_3 : List Int := [-6,-6,1,-6,-1,6,6,1,-6,-1,-1,6]
private theorem k743_3 : ClosedSkeleton12 w743_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w743_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w743_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_3 28 (by decide +kernel))
private def w743_4 : List Int := [6,1,-6,1,1,6,6,1,-6,-1,-1,6]
private theorem k743_4 : ClosedSkeleton12 w743_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w743_5 : List Int := [-1,-6,-1,6,6,6,6,1,-6,-1,-1,6]
private theorem k743_5 : ClosedSkeleton12 w743_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket743 : List (List Int) := [w743_0,w743_1,w743_2,w743_3,w743_4,w743_5]
private theorem cov743 : dfaShardWords suffix743 6 = bucket743 := by decide +kernel
theorem close743 (v : List Int) (hv : v ∈ dfaShardWords suffix743 6) : ClosedSkeleton12 v := by
  rw [cov743] at hv
  simp only [bucket743,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k743_0
  · exact hv.symm ▸ k743_1
  · exact hv.symm ▸ k743_2
  · exact hv.symm ▸ k743_3
  · exact hv.symm ▸ k743_4
  · exact hv.symm ▸ k743_5
#print axioms close743
end AK3.Cost13.Batch
