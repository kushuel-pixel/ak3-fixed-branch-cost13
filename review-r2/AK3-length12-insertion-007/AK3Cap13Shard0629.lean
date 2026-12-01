import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix629 : List Int := [6,6,-1,6,1,-6]
private def w629_0 : List Int := [-6,-1,-1,-1,-1,-1,6,6,-1,6,1,-6]
private theorem k629_0 : ClosedSkeleton12 w629_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_1 : List Int := [-1,-1,-1,-1,-6,-1,6,6,-1,6,1,-6]
private theorem k629_1 : ClosedSkeleton12 w629_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_2 : List Int := [6,6,6,6,6,1,6,6,-1,6,1,-6]
private theorem k629_2 : ClosedSkeleton12 w629_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_3 : List Int := [-6,-6,1,-6,-1,6,6,6,-1,6,1,-6]
private theorem k629_3 : ClosedSkeleton12 w629_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_4 : List Int := [6,1,-6,1,1,6,6,6,-1,6,1,-6]
private theorem k629_4 : ClosedSkeleton12 w629_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_5 : List Int := [-1,-6,-1,6,6,6,6,6,-1,6,1,-6]
private theorem k629_5 : ClosedSkeleton12 w629_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w629_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w629_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w629_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w629_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w629_5 28 (by decide +kernel))
def bucket629 : List (List Int) := [w629_0,w629_1,w629_2,w629_3,w629_4,w629_5]
private theorem cov629 : dfaShardWords suffix629 6 = bucket629 := by decide +kernel
theorem close629 (v : List Int) (hv : v ∈ dfaShardWords suffix629 6) : ClosedSkeleton12 v := by
  rw [cov629] at hv
  simp only [bucket629,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k629_0
  · exact hv.symm ▸ k629_1
  · exact hv.symm ▸ k629_2
  · exact hv.symm ▸ k629_3
  · exact hv.symm ▸ k629_4
  · exact hv.symm ▸ k629_5
#print axioms close629
end AK3.Cost13.Batch
