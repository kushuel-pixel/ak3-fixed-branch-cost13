import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix362 : List Int := [6,-1,-6,1,-6,1]
private def w362_0 : List Int := [-6,1,6,-1,-1,-1,6,-1,-6,1,-6,1]
private theorem k362_0 : ClosedSkeleton12 w362_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_1 : List Int := [6,6,1,6,-1,-1,6,-1,-6,1,-6,1]
private theorem k362_1 : ClosedSkeleton12 w362_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w362_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w362_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w362_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w362_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w362_1 28 (by decide +kernel))
private def w362_2 : List Int := [-1,-6,-1,-6,-6,-1,6,-1,-6,1,-6,1]
private theorem k362_2 : ClosedSkeleton12 w362_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_3 : List Int := [1,1,-6,-1,6,-1,6,-1,-6,1,-6,1]
private theorem k362_3 : ClosedSkeleton12 w362_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_4 : List Int := [-6,1,6,1,1,1,6,-1,-6,1,-6,1]
private theorem k362_4 : ClosedSkeleton12 w362_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_5 : List Int := [6,6,1,6,1,1,6,-1,-6,1,-6,1]
private theorem k362_5 : ClosedSkeleton12 w362_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_6 : List Int := [-1,-6,-1,-6,-6,1,6,-1,-6,1,-6,1]
private theorem k362_6 : ClosedSkeleton12 w362_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_7 : List Int := [1,1,-6,-1,6,1,6,-1,-6,1,-6,1]
private theorem k362_7 : ClosedSkeleton12 w362_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_8 : List Int := [1,1,6,6,-1,6,6,-1,-6,1,-6,1]
private theorem k362_8 : ClosedSkeleton12 w362_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_9 : List Int := [-1,6,6,1,1,6,6,-1,-6,1,-6,1]
private theorem k362_9 : ClosedSkeleton12 w362_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_10 : List Int := [-6,-6,-6,-6,1,6,6,-1,-6,1,-6,1]
private theorem k362_10 : ClosedSkeleton12 w362_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w362_11 : List Int := [6,1,-6,-1,6,6,6,-1,-6,1,-6,1]
private theorem k362_11 : ClosedSkeleton12 w362_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket362 : List (List Int) := [w362_0,w362_1,w362_2,w362_3,w362_4,w362_5,w362_6,w362_7,w362_8,w362_9,w362_10,w362_11]
private theorem cov362 : dfaShardWords suffix362 6 = bucket362 := by decide +kernel
theorem close362 (v : List Int) (hv : v ∈ dfaShardWords suffix362 6) : ClosedSkeleton12 v := by
  rw [cov362] at hv
  simp only [bucket362,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k362_0
  · exact hv.symm ▸ k362_1
  · exact hv.symm ▸ k362_2
  · exact hv.symm ▸ k362_3
  · exact hv.symm ▸ k362_4
  · exact hv.symm ▸ k362_5
  · exact hv.symm ▸ k362_6
  · exact hv.symm ▸ k362_7
  · exact hv.symm ▸ k362_8
  · exact hv.symm ▸ k362_9
  · exact hv.symm ▸ k362_10
  · exact hv.symm ▸ k362_11
#print axioms close362
end AK3.Cost13.Batch
