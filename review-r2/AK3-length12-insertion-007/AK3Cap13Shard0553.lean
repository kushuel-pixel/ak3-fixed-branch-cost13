import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix553 : List Int := [1,-6,1,6,-1,-6]
private def w553_0 : List Int := [6,-1,-1,-1,6,1,1,-6,1,6,-1,-6]
private theorem k553_0 : ClosedSkeleton12 w553_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_1 : List Int := [6,1,1,1,6,1,1,-6,1,6,-1,-6]
private theorem k553_1 : ClosedSkeleton12 w553_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,1,6,-1,-6]
private theorem k553_2 : ClosedSkeleton12 w553_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,1,6,-1,-6]
private theorem k553_3 : ClosedSkeleton12 w553_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,1,6,-1,-6]
private theorem k553_4 : ClosedSkeleton12 w553_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_5 : List Int := [6,6,1,-6,-6,-6,1,-6,1,6,-1,-6]
private theorem k553_5 : ClosedSkeleton12 w553_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,1,6,-1,-6]
private theorem k553_6 : ClosedSkeleton12 w553_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w553_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w553_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w553_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w553_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w553_6 28 (by decide +kernel))
private def w553_7 : List Int := [-6,1,6,-1,6,6,1,-6,1,6,-1,-6]
private theorem k553_7 : ClosedSkeleton12 w553_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_8 : List Int := [-6,1,6,1,6,6,1,-6,1,6,-1,-6]
private theorem k553_8 : ClosedSkeleton12 w553_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w553_9 : List Int := [6,6,1,6,6,6,1,-6,1,6,-1,-6]
private theorem k553_9 : ClosedSkeleton12 w553_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket553 : List (List Int) := [w553_0,w553_1,w553_2,w553_3,w553_4,w553_5,w553_6,w553_7,w553_8,w553_9]
private theorem cov553 : dfaShardWords suffix553 6 = bucket553 := by decide +kernel
theorem close553 (v : List Int) (hv : v ∈ dfaShardWords suffix553 6) : ClosedSkeleton12 v := by
  rw [cov553] at hv
  simp only [bucket553,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k553_0
  · exact hv.symm ▸ k553_1
  · exact hv.symm ▸ k553_2
  · exact hv.symm ▸ k553_3
  · exact hv.symm ▸ k553_4
  · exact hv.symm ▸ k553_5
  · exact hv.symm ▸ k553_6
  · exact hv.symm ▸ k553_7
  · exact hv.symm ▸ k553_8
  · exact hv.symm ▸ k553_9
#print axioms close553
end AK3.Cost13.Batch
