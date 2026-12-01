import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix626 : List Int := [-6,-6,-1,6,1,-6]
private def w626_0 : List Int := [-6,1,-6,-6,-1,-1,-6,-6,-1,6,1,-6]
private theorem k626_0 : ClosedSkeleton12 w626_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_1 : List Int := [-1,-6,-1,6,-1,-1,-6,-6,-1,6,1,-6]
private theorem k626_1 : ClosedSkeleton12 w626_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,-6,-1,6,1,-6]
private theorem k626_2 : ClosedSkeleton12 w626_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_3 : List Int := [6,6,-1,-1,6,-1,-6,-6,-1,6,1,-6]
private theorem k626_3 : ClosedSkeleton12 w626_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_4 : List Int := [-1,6,6,-1,6,-1,-6,-6,-1,6,1,-6]
private theorem k626_4 : ClosedSkeleton12 w626_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_5 : List Int := [-6,1,-6,-6,1,1,-6,-6,-1,6,1,-6]
private theorem k626_5 : ClosedSkeleton12 w626_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_6 : List Int := [-1,-6,-1,6,1,1,-6,-6,-1,6,1,-6]
private theorem k626_6 : ClosedSkeleton12 w626_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_7 : List Int := [-6,-1,-1,-6,-6,1,-6,-6,-1,6,1,-6]
private theorem k626_7 : ClosedSkeleton12 w626_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_8 : List Int := [6,6,-1,-1,6,1,-6,-6,-1,6,1,-6]
private theorem k626_8 : ClosedSkeleton12 w626_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_9 : List Int := [-1,6,6,-1,6,1,-6,-6,-1,6,1,-6]
private theorem k626_9 : ClosedSkeleton12 w626_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_10 : List Int := [-6,-6,1,-6,-1,-6,-6,-6,-1,6,1,-6]
private theorem k626_10 : ClosedSkeleton12 w626_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_11 : List Int := [6,1,-6,1,1,-6,-6,-6,-1,6,1,-6]
private theorem k626_11 : ClosedSkeleton12 w626_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w626_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w626_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w626_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w626_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w626_11 28 (by decide +kernel))
private def w626_12 : List Int := [1,1,-6,-1,-6,-6,-6,-6,-1,6,1,-6]
private theorem k626_12 : ClosedSkeleton12 w626_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket626 : List (List Int) := [w626_0,w626_1,w626_2,w626_3,w626_4,w626_5,w626_6,w626_7,w626_8,w626_9,w626_10,w626_11,w626_12]
private theorem cov626 : dfaShardWords suffix626 6 = bucket626 := by decide +kernel
theorem close626 (v : List Int) (hv : v ∈ dfaShardWords suffix626 6) : ClosedSkeleton12 v := by
  rw [cov626] at hv
  simp only [bucket626,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k626_0
  · exact hv.symm ▸ k626_1
  · exact hv.symm ▸ k626_2
  · exact hv.symm ▸ k626_3
  · exact hv.symm ▸ k626_4
  · exact hv.symm ▸ k626_5
  · exact hv.symm ▸ k626_6
  · exact hv.symm ▸ k626_7
  · exact hv.symm ▸ k626_8
  · exact hv.symm ▸ k626_9
  · exact hv.symm ▸ k626_10
  · exact hv.symm ▸ k626_11
  · exact hv.symm ▸ k626_12
#print axioms close626
end AK3.Cost13.Batch
