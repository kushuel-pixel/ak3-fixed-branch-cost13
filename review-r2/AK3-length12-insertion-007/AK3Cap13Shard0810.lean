import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix810 : List Int := [1,1,1,1,1,6]
private def w810_0 : List Int := [-1,-6,-6,-6,-6,1,1,1,1,1,1,6]
private theorem k810_0 : ClosedSkeleton12 w810_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_1 : List Int := [1,-6,-1,6,-1,-6,1,1,1,1,1,6]
private theorem k810_1 : ClosedSkeleton12 w810_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_2 : List Int := [1,-6,1,6,-1,-6,1,1,1,1,1,6]
private theorem k810_2 : ClosedSkeleton12 w810_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_3 : List Int := [-6,-1,-6,-6,1,-6,1,1,1,1,1,6]
private theorem k810_3 : ClosedSkeleton12 w810_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_4 : List Int := [1,6,1,-6,-1,6,1,1,1,1,1,6]
private theorem k810_4 : ClosedSkeleton12 w810_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_5 : List Int := [6,-1,-6,-6,1,6,1,1,1,1,1,6]
private theorem k810_5 : ClosedSkeleton12 w810_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_6 : List Int := [6,-1,6,6,1,6,1,1,1,1,1,6]
private theorem k810_6 : ClosedSkeleton12 w810_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w810_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w810_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w810_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w810_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w810_6 28 (by decide +kernel))
def bucket810 : List (List Int) := [w810_0,w810_1,w810_2,w810_3,w810_4,w810_5,w810_6]
private theorem cov810 : dfaShardWords suffix810 6 = bucket810 := by decide +kernel
theorem close810 (v : List Int) (hv : v ∈ dfaShardWords suffix810 6) : ClosedSkeleton12 v := by
  rw [cov810] at hv
  simp only [bucket810,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k810_0
  · exact hv.symm ▸ k810_1
  · exact hv.symm ▸ k810_2
  · exact hv.symm ▸ k810_3
  · exact hv.symm ▸ k810_4
  · exact hv.symm ▸ k810_5
  · exact hv.symm ▸ k810_6
#print axioms close810
end AK3.Cost13.Batch
