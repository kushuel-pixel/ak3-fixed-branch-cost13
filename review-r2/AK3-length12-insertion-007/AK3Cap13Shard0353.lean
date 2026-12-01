import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix353 : List Int := [6,1,1,1,-6,1]
private def w353_0 : List Int := [6,6,-1,-6,-6,-1,6,1,1,1,-6,1]
private theorem k353_0 : ClosedSkeleton12 w353_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_1 : List Int := [-6,1,1,6,1,1,6,1,1,1,-6,1]
private theorem k353_1 : ClosedSkeleton12 w353_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w353_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w353_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w353_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w353_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w353_1 28 (by decide +kernel))
private def w353_2 : List Int := [6,-1,-6,1,-6,1,6,1,1,1,-6,1]
private theorem k353_2 : ClosedSkeleton12 w353_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_3 : List Int := [6,-1,6,1,-6,1,6,1,1,1,-6,1]
private theorem k353_3 : ClosedSkeleton12 w353_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_4 : List Int := [-1,-6,-1,-1,6,1,6,1,1,1,-6,1]
private theorem k353_4 : ClosedSkeleton12 w353_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_5 : List Int := [-1,-1,-6,-1,-1,6,6,1,1,1,-6,1]
private theorem k353_5 : ClosedSkeleton12 w353_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_6 : List Int := [-1,-1,-6,1,1,6,6,1,1,1,-6,1]
private theorem k353_6 : ClosedSkeleton12 w353_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket353 : List (List Int) := [w353_0,w353_1,w353_2,w353_3,w353_4,w353_5,w353_6]
private theorem cov353 : dfaShardWords suffix353 6 = bucket353 := by decide +kernel
theorem close353 (v : List Int) (hv : v ∈ dfaShardWords suffix353 6) : ClosedSkeleton12 v := by
  rw [cov353] at hv
  simp only [bucket353,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k353_0
  · exact hv.symm ▸ k353_1
  · exact hv.symm ▸ k353_2
  · exact hv.symm ▸ k353_3
  · exact hv.symm ▸ k353_4
  · exact hv.symm ▸ k353_5
  · exact hv.symm ▸ k353_6
#print axioms close353
end AK3.Cost13.Batch
