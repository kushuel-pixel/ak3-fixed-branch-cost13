import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix297 : List Int := [-1,-1,-1,6,1,1]
private def w297_0 : List Int := [1,1,6,6,-1,-1,-1,-1,-1,6,1,1]
private theorem k297_0 : ClosedSkeleton12 w297_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_1 : List Int := [-6,1,6,-1,-6,-1,-1,-1,-1,6,1,1]
private theorem k297_1 : ClosedSkeleton12 w297_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_2 : List Int := [-6,1,6,1,-6,-1,-1,-1,-1,6,1,1]
private theorem k297_2 : ClosedSkeleton12 w297_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_3 : List Int := [6,1,-6,-1,6,-1,-1,-1,-1,6,1,1]
private theorem k297_3 : ClosedSkeleton12 w297_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_4 : List Int := [1,-6,-1,6,-1,-6,-1,-1,-1,6,1,1]
private theorem k297_4 : ClosedSkeleton12 w297_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_5 : List Int := [1,-6,1,6,-1,-6,-1,-1,-1,6,1,1]
private theorem k297_5 : ClosedSkeleton12 w297_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_6 : List Int := [-6,-1,-6,-6,1,-6,-1,-1,-1,6,1,1]
private theorem k297_6 : ClosedSkeleton12 w297_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_7 : List Int := [1,6,1,-6,-1,6,-1,-1,-1,6,1,1]
private theorem k297_7 : ClosedSkeleton12 w297_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w297_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w297_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w297_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w297_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w297_7 28 (by decide +kernel))
private def w297_8 : List Int := [6,-1,-6,-6,1,6,-1,-1,-1,6,1,1]
private theorem k297_8 : ClosedSkeleton12 w297_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_9 : List Int := [6,-1,6,6,1,6,-1,-1,-1,6,1,1]
private theorem k297_9 : ClosedSkeleton12 w297_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket297 : List (List Int) := [w297_0,w297_1,w297_2,w297_3,w297_4,w297_5,w297_6,w297_7,w297_8,w297_9]
private theorem cov297 : dfaShardWords suffix297 6 = bucket297 := by decide +kernel
theorem close297 (v : List Int) (hv : v ∈ dfaShardWords suffix297 6) : ClosedSkeleton12 v := by
  rw [cov297] at hv
  simp only [bucket297,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k297_0
  · exact hv.symm ▸ k297_1
  · exact hv.symm ▸ k297_2
  · exact hv.symm ▸ k297_3
  · exact hv.symm ▸ k297_4
  · exact hv.symm ▸ k297_5
  · exact hv.symm ▸ k297_6
  · exact hv.symm ▸ k297_7
  · exact hv.symm ▸ k297_8
  · exact hv.symm ▸ k297_9
#print axioms close297
end AK3.Cost13.Batch
