import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix47 : List Int := [6,-1,-6,-6,-1,-1]
private def w47_0 : List Int := [-1,-1,6,-1,-1,-1,6,-1,-6,-6,-1,-1]
private theorem k47_0 : ClosedSkeleton12 w47_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_1 : List Int := [-1,6,-1,6,-1,-1,6,-1,-6,-6,-1,-1]
private theorem k47_1 : ClosedSkeleton12 w47_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_2 : List Int := [6,-1,-1,-6,-6,-1,6,-1,-6,-6,-1,-1]
private theorem k47_2 : ClosedSkeleton12 w47_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_3 : List Int := [-6,-6,-1,-1,6,-1,6,-1,-6,-6,-1,-1]
private theorem k47_3 : ClosedSkeleton12 w47_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w47_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w47_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w47_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w47_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w47_3 28 (by decide +kernel))
private def w47_4 : List Int := [-1,-1,6,1,1,1,6,-1,-6,-6,-1,-1]
private theorem k47_4 : ClosedSkeleton12 w47_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_5 : List Int := [6,1,-6,-6,1,1,6,-1,-6,-6,-1,-1]
private theorem k47_5 : ClosedSkeleton12 w47_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_6 : List Int := [-1,-6,-6,-1,6,1,6,-1,-6,-6,-1,-1]
private theorem k47_6 : ClosedSkeleton12 w47_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_7 : List Int := [-1,-6,-6,-6,-1,6,6,-1,-6,-6,-1,-1]
private theorem k47_7 : ClosedSkeleton12 w47_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_8 : List Int := [6,6,-1,6,-1,6,6,-1,-6,-6,-1,-1]
private theorem k47_8 : ClosedSkeleton12 w47_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_9 : List Int := [-1,6,6,6,-1,6,6,-1,-6,-6,-1,-1]
private theorem k47_9 : ClosedSkeleton12 w47_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_10 : List Int := [-6,-1,6,1,1,6,6,-1,-6,-6,-1,-1]
private theorem k47_10 : ClosedSkeleton12 w47_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_11 : List Int := [-1,-1,-6,-1,6,6,6,-1,-6,-6,-1,-1]
private theorem k47_11 : ClosedSkeleton12 w47_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_12 : List Int := [-1,-1,-6,1,6,6,6,-1,-6,-6,-1,-1]
private theorem k47_12 : ClosedSkeleton12 w47_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket47 : List (List Int) := [w47_0,w47_1,w47_2,w47_3,w47_4,w47_5,w47_6,w47_7,w47_8,w47_9,w47_10,w47_11,w47_12]
private theorem cov47 : dfaShardWords suffix47 6 = bucket47 := by decide +kernel
theorem close47 (v : List Int) (hv : v ∈ dfaShardWords suffix47 6) : ClosedSkeleton12 v := by
  rw [cov47] at hv
  simp only [bucket47,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k47_0
  · exact hv.symm ▸ k47_1
  · exact hv.symm ▸ k47_2
  · exact hv.symm ▸ k47_3
  · exact hv.symm ▸ k47_4
  · exact hv.symm ▸ k47_5
  · exact hv.symm ▸ k47_6
  · exact hv.symm ▸ k47_7
  · exact hv.symm ▸ k47_8
  · exact hv.symm ▸ k47_9
  · exact hv.symm ▸ k47_10
  · exact hv.symm ▸ k47_11
  · exact hv.symm ▸ k47_12
#print axioms close47
end AK3.Cost13.Batch
