import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix702 : List Int := [-1,-1,-1,-6,-6,-6]
private def w702_0 : List Int := [6,-1,-6,1,-6,-1,-1,-1,-1,-6,-6,-6]
private theorem k702_0 : ClosedSkeleton12 w702_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_1 : List Int := [6,-1,6,1,-6,-1,-1,-1,-1,-6,-6,-6]
private theorem k702_1 : ClosedSkeleton12 w702_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-1,-1,-6,-6,-6]
private theorem k702_2 : ClosedSkeleton12 w702_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_3 : List Int := [-1,6,1,-6,-1,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_3 : ClosedSkeleton12 w702_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_4 : List Int := [-1,6,1,6,-1,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_4 : ClosedSkeleton12 w702_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_5 : List Int := [1,6,-1,-6,1,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_5 : ClosedSkeleton12 w702_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_6 : List Int := [6,6,1,1,-6,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_6 : ClosedSkeleton12 w702_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-1,-1,-6,-6,-6]
private theorem k702_7 : ClosedSkeleton12 w702_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w702_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w702_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w702_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w702_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w702_7 28 (by decide +kernel))
def bucket702 : List (List Int) := [w702_0,w702_1,w702_2,w702_3,w702_4,w702_5,w702_6,w702_7]
private theorem cov702 : dfaShardWords suffix702 6 = bucket702 := by decide +kernel
theorem close702 (v : List Int) (hv : v ∈ dfaShardWords suffix702 6) : ClosedSkeleton12 v := by
  rw [cov702] at hv
  simp only [bucket702,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k702_0
  · exact hv.symm ▸ k702_1
  · exact hv.symm ▸ k702_2
  · exact hv.symm ▸ k702_3
  · exact hv.symm ▸ k702_4
  · exact hv.symm ▸ k702_5
  · exact hv.symm ▸ k702_6
  · exact hv.symm ▸ k702_7
#print axioms close702
end AK3.Cost13.Batch
