import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix674 : List Int := [6,6,6,-1,-6,-6]
private def w674_0 : List Int := [-1,-1,-1,-1,-6,1,6,6,6,-1,-6,-6]
private theorem k674_0 : ClosedSkeleton12 w674_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_1 : List Int := [6,-1,-6,-1,-1,6,6,6,6,-1,-6,-6]
private theorem k674_1 : ClosedSkeleton12 w674_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_2 : List Int := [6,-1,6,-1,-1,6,6,6,6,-1,-6,-6]
private theorem k674_2 : ClosedSkeleton12 w674_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w674_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 28 (by decide +kernel))
private def w674_3 : List Int := [-6,-6,-1,-6,1,6,6,6,6,-1,-6,-6]
private theorem k674_3 : ClosedSkeleton12 w674_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_4 : List Int := [-6,-6,-1,6,1,6,6,6,6,-1,-6,-6]
private theorem k674_4 : ClosedSkeleton12 w674_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_5 : List Int := [-1,-6,1,6,6,6,6,6,6,-1,-6,-6]
private theorem k674_5 : ClosedSkeleton12 w674_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket674 : List (List Int) := [w674_0,w674_1,w674_2,w674_3,w674_4,w674_5]
private theorem cov674 : dfaShardWords suffix674 6 = bucket674 := by decide +kernel
theorem close674 (v : List Int) (hv : v ∈ dfaShardWords suffix674 6) : ClosedSkeleton12 v := by
  rw [cov674] at hv
  simp only [bucket674,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k674_0
  · exact hv.symm ▸ k674_1
  · exact hv.symm ▸ k674_2
  · exact hv.symm ▸ k674_3
  · exact hv.symm ▸ k674_4
  · exact hv.symm ▸ k674_5
#print axioms close674
end AK3.Cost13.Batch
