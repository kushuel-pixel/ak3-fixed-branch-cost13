import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix110 : List Int := [6,1,1,1,-6,-1]
private def w110_0 : List Int := [-1,-1,-1,-1,-1,-1,6,1,1,1,-6,-1]
private theorem k110_0 : ClosedSkeleton12 w110_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_1 : List Int := [-6,1,1,6,-1,-1,6,1,1,1,-6,-1]
private theorem k110_1 : ClosedSkeleton12 w110_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_2 : List Int := [6,1,6,-1,-6,-1,6,1,1,1,-6,-1]
private theorem k110_2 : ClosedSkeleton12 w110_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_3 : List Int := [1,-6,-1,-1,6,-1,6,1,1,1,-6,-1]
private theorem k110_3 : ClosedSkeleton12 w110_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w110_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w110_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w110_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w110_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w110_3 28 (by decide +kernel))
private def w110_4 : List Int := [1,-6,1,1,6,-1,6,1,1,1,-6,-1]
private theorem k110_4 : ClosedSkeleton12 w110_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_5 : List Int := [1,1,1,1,1,1,6,1,1,1,-6,-1]
private theorem k110_5 : ClosedSkeleton12 w110_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_6 : List Int := [6,6,-1,-6,-6,1,6,1,1,1,-6,-1]
private theorem k110_6 : ClosedSkeleton12 w110_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_7 : List Int := [1,1,-6,-1,-1,6,6,1,1,1,-6,-1]
private theorem k110_7 : ClosedSkeleton12 w110_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w110_8 : List Int := [6,6,6,6,6,6,6,1,1,1,-6,-1]
private theorem k110_8 : ClosedSkeleton12 w110_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket110 : List (List Int) := [w110_0,w110_1,w110_2,w110_3,w110_4,w110_5,w110_6,w110_7,w110_8]
private theorem cov110 : dfaShardWords suffix110 6 = bucket110 := by decide +kernel
theorem close110 (v : List Int) (hv : v ∈ dfaShardWords suffix110 6) : ClosedSkeleton12 v := by
  rw [cov110] at hv
  simp only [bucket110,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k110_0
  · exact hv.symm ▸ k110_1
  · exact hv.symm ▸ k110_2
  · exact hv.symm ▸ k110_3
  · exact hv.symm ▸ k110_4
  · exact hv.symm ▸ k110_5
  · exact hv.symm ▸ k110_6
  · exact hv.symm ▸ k110_7
  · exact hv.symm ▸ k110_8
#print axioms close110
end AK3.Cost13.Batch
