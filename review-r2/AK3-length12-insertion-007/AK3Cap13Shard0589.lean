import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix589 : List Int := [-6,1,6,1,1,-6]
private def w589_0 : List Int := [1,1,-6,-1,-1,-1,-6,1,6,1,1,-6]
private theorem k589_0 : ClosedSkeleton12 w589_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w589_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_0 28 (by decide +kernel))
private def w589_1 : List Int := [6,6,6,6,6,-1,-6,1,6,1,1,-6]
private theorem k589_1 : ClosedSkeleton12 w589_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w589_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_1 28 (by decide +kernel))
private def w589_2 : List Int := [-6,1,1,1,1,1,-6,1,6,1,1,-6]
private theorem k589_2 : ClosedSkeleton12 w589_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w589_3 : List Int := [1,1,-6,1,1,1,-6,1,6,1,1,-6]
private theorem k589_3 : ClosedSkeleton12 w589_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w589_4 : List Int := [1,-6,-6,-6,1,-6,-6,1,6,1,1,-6]
private theorem k589_4 : ClosedSkeleton12 w589_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w589_5 : List Int := [1,6,6,6,1,-6,-6,1,6,1,1,-6]
private theorem k589_5 : ClosedSkeleton12 w589_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket589 : List (List Int) := [w589_0,w589_1,w589_2,w589_3,w589_4,w589_5]
private theorem cov589 : dfaShardWords suffix589 6 = bucket589 := by decide +kernel
theorem close589 (v : List Int) (hv : v ∈ dfaShardWords suffix589 6) : ClosedSkeleton12 v := by
  rw [cov589] at hv
  simp only [bucket589,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k589_0
  · exact hv.symm ▸ k589_1
  · exact hv.symm ▸ k589_2
  · exact hv.symm ▸ k589_3
  · exact hv.symm ▸ k589_4
  · exact hv.symm ▸ k589_5
#print axioms close589
end AK3.Cost13.Batch
