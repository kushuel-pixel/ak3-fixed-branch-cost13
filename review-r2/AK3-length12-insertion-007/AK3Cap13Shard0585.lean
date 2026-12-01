import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix585 : List Int := [-1,-1,6,1,1,-6]
private def w585_0 : List Int := [-6,-1,-6,-1,-1,-1,-1,-1,6,1,1,-6]
private theorem k585_0 : ClosedSkeleton12 w585_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_1 : List Int := [1,1,6,1,-6,-1,-1,-1,6,1,1,-6]
private theorem k585_1 : ClosedSkeleton12 w585_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w585_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w585_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w585_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w585_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w585_1 28 (by decide +kernel))
private def w585_2 : List Int := [-1,6,1,-6,-6,-1,-1,-1,6,1,1,-6]
private theorem k585_2 : ClosedSkeleton12 w585_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_3 : List Int := [1,1,6,1,6,-1,-1,-1,6,1,1,-6]
private theorem k585_3 : ClosedSkeleton12 w585_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_4 : List Int := [-1,6,1,6,6,-1,-1,-1,6,1,1,-6]
private theorem k585_4 : ClosedSkeleton12 w585_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_5 : List Int := [-6,-6,-6,-6,-1,-6,-1,-1,6,1,1,-6]
private theorem k585_5 : ClosedSkeleton12 w585_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_6 : List Int := [-1,-6,-6,-6,-6,-6,-1,-1,6,1,1,-6]
private theorem k585_6 : ClosedSkeleton12 w585_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_7 : List Int := [1,1,1,1,1,6,-1,-1,6,1,1,-6]
private theorem k585_7 : ClosedSkeleton12 w585_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket585 : List (List Int) := [w585_0,w585_1,w585_2,w585_3,w585_4,w585_5,w585_6,w585_7]
private theorem cov585 : dfaShardWords suffix585 6 = bucket585 := by decide +kernel
theorem close585 (v : List Int) (hv : v ∈ dfaShardWords suffix585 6) : ClosedSkeleton12 v := by
  rw [cov585] at hv
  simp only [bucket585,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k585_0
  · exact hv.symm ▸ k585_1
  · exact hv.symm ▸ k585_2
  · exact hv.symm ▸ k585_3
  · exact hv.symm ▸ k585_4
  · exact hv.symm ▸ k585_5
  · exact hv.symm ▸ k585_6
  · exact hv.symm ▸ k585_7
#print axioms close585
end AK3.Cost13.Batch
