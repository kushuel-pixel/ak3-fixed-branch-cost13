import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix5 : List Int := [-6,-6,-1,-1,-1,-1]
private def w5_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-6,-1,-1,-1,-1]
private theorem k5_0 : ClosedSkeleton12 w5_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_1 : List Int := [-6,1,6,6,6,-1,-6,-6,-1,-1,-1,-1]
private theorem k5_1 : ClosedSkeleton12 w5_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_2 : List Int := [-1,-6,1,1,1,1,-6,-6,-1,-1,-1,-1]
private theorem k5_2 : ClosedSkeleton12 w5_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_3 : ClosedSkeleton12 w5_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_4 : List Int := [6,6,6,-1,-6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_4 : ClosedSkeleton12 w5_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w5_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w5_4 28 (by decide +kernel))
private def w5_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_5 : ClosedSkeleton12 w5_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_6 : List Int := [-6,-1,6,6,6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_6 : ClosedSkeleton12 w5_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_7 : List Int := [-6,1,1,6,1,-6,-6,-6,-1,-1,-1,-1]
private theorem k5_7 : ClosedSkeleton12 w5_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w5_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w5_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w5_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_7 28 (by decide +kernel))
private def w5_8 : List Int := [6,-1,-6,1,-6,-6,-6,-6,-1,-1,-1,-1]
private theorem k5_8 : ClosedSkeleton12 w5_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_9 : List Int := [6,-1,6,1,-6,-6,-6,-6,-1,-1,-1,-1]
private theorem k5_9 : ClosedSkeleton12 w5_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket5 : List (List Int) := [w5_0,w5_1,w5_2,w5_3,w5_4,w5_5,w5_6,w5_7,w5_8,w5_9]
private theorem cov5 : dfaShardWords suffix5 6 = bucket5 := by decide +kernel
theorem close5 (v : List Int) (hv : v ∈ dfaShardWords suffix5 6) : ClosedSkeleton12 v := by
  rw [cov5] at hv
  simp only [bucket5,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k5_0
  · exact hv.symm ▸ k5_1
  · exact hv.symm ▸ k5_2
  · exact hv.symm ▸ k5_3
  · exact hv.symm ▸ k5_4
  · exact hv.symm ▸ k5_5
  · exact hv.symm ▸ k5_6
  · exact hv.symm ▸ k5_7
  · exact hv.symm ▸ k5_8
  · exact hv.symm ▸ k5_9
#print axioms close5
end AK3.Cost13.Batch
