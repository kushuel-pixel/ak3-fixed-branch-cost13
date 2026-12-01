import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix411 : List Int := [-1,6,-1,-1,6,1]
private def w411_0 : List Int := [6,1,6,-1,-1,-1,-1,6,-1,-1,6,1]
private theorem k411_0 : ClosedSkeleton12 w411_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w411_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w411_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w411_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w411_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w411_0 28 (by decide +kernel))
private def w411_1 : List Int := [-1,6,-1,-6,-6,-1,-1,6,-1,-1,6,1]
private theorem k411_1 : ClosedSkeleton12 w411_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_2 : List Int := [1,1,6,-1,6,-1,-1,6,-1,-1,6,1]
private theorem k411_2 : ClosedSkeleton12 w411_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_3 : List Int := [-6,-1,-1,-6,1,-6,-1,6,-1,-1,6,1]
private theorem k411_3 : ClosedSkeleton12 w411_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_4 : List Int := [6,-1,-6,-1,-6,-6,-1,6,-1,-1,6,1]
private theorem k411_4 : ClosedSkeleton12 w411_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_5 : List Int := [6,-1,6,-1,-6,-6,-1,6,-1,-1,6,1]
private theorem k411_5 : ClosedSkeleton12 w411_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_6 : List Int := [6,1,1,-6,-1,6,-1,6,-1,-1,6,1]
private theorem k411_6 : ClosedSkeleton12 w411_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_7 : List Int := [6,1,1,6,-1,6,-1,6,-1,-1,6,1]
private theorem k411_7 : ClosedSkeleton12 w411_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_8 : List Int := [6,6,6,6,1,6,-1,6,-1,-1,6,1]
private theorem k411_8 : ClosedSkeleton12 w411_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_9 : List Int := [-6,1,-6,1,6,6,-1,6,-1,-1,6,1]
private theorem k411_9 : ClosedSkeleton12 w411_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket411 : List (List Int) := [w411_0,w411_1,w411_2,w411_3,w411_4,w411_5,w411_6,w411_7,w411_8,w411_9]
private theorem cov411 : dfaShardWords suffix411 6 = bucket411 := by decide +kernel
theorem close411 (v : List Int) (hv : v ∈ dfaShardWords suffix411 6) : ClosedSkeleton12 v := by
  rw [cov411] at hv
  simp only [bucket411,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k411_0
  · exact hv.symm ▸ k411_1
  · exact hv.symm ▸ k411_2
  · exact hv.symm ▸ k411_3
  · exact hv.symm ▸ k411_4
  · exact hv.symm ▸ k411_5
  · exact hv.symm ▸ k411_6
  · exact hv.symm ▸ k411_7
  · exact hv.symm ▸ k411_8
  · exact hv.symm ▸ k411_9
#print axioms close411
end AK3.Cost13.Batch
