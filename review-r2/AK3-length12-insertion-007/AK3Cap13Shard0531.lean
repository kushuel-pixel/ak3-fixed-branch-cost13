import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix531 : List Int := [-1,-1,-6,-6,-1,-6]
private def w531_0 : List Int := [-1,-6,-6,-1,-1,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_0 : ClosedSkeleton12 w531_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_1 : List Int := [-1,6,-1,-1,-6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_1 : ClosedSkeleton12 w531_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_2 : List Int := [-6,-1,-6,1,-6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_2 : ClosedSkeleton12 w531_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_3 : List Int := [-1,6,-1,-1,6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_3 : ClosedSkeleton12 w531_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_4 : List Int := [-6,-1,-6,1,6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_4 : ClosedSkeleton12 w531_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_5 : List Int := [-6,-1,-1,-1,-1,-6,-1,-1,-6,-6,-1,-6]
private theorem k531_5 : ClosedSkeleton12 w531_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_6 : List Int := [-1,-1,-1,-1,-6,-6,-1,-1,-6,-6,-1,-6]
private theorem k531_6 : ClosedSkeleton12 w531_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_7 : List Int := [-1,-6,1,6,-1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_7 : ClosedSkeleton12 w531_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_8 : List Int := [-6,-6,-6,1,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_8 : ClosedSkeleton12 w531_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_9 : List Int := [6,6,6,1,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_9 : ClosedSkeleton12 w531_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_10 : List Int := [1,-6,-1,6,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_10 : ClosedSkeleton12 w531_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_11 : List Int := [1,-6,1,6,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_11 : ClosedSkeleton12 w531_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_12 : List Int := [6,6,1,1,6,6,-1,-1,-6,-6,-1,-6]
private theorem k531_12 : ClosedSkeleton12 w531_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w531_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w531_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w531_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w531_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w531_12 28 (by decide +kernel))
private def w531_13 : List Int := [1,1,6,6,6,6,-1,-1,-6,-6,-1,-6]
private theorem k531_13 : ClosedSkeleton12 w531_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket531 : List (List Int) := [w531_0,w531_1,w531_2,w531_3,w531_4,w531_5,w531_6,w531_7,w531_8,w531_9,w531_10,w531_11,w531_12,w531_13]
private theorem cov531 : dfaShardWords suffix531 6 = bucket531 := by decide +kernel
theorem close531 (v : List Int) (hv : v ∈ dfaShardWords suffix531 6) : ClosedSkeleton12 v := by
  rw [cov531] at hv
  simp only [bucket531,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k531_0
  · exact hv.symm ▸ k531_1
  · exact hv.symm ▸ k531_2
  · exact hv.symm ▸ k531_3
  · exact hv.symm ▸ k531_4
  · exact hv.symm ▸ k531_5
  · exact hv.symm ▸ k531_6
  · exact hv.symm ▸ k531_7
  · exact hv.symm ▸ k531_8
  · exact hv.symm ▸ k531_9
  · exact hv.symm ▸ k531_10
  · exact hv.symm ▸ k531_11
  · exact hv.symm ▸ k531_12
  · exact hv.symm ▸ k531_13
#print axioms close531
end AK3.Cost13.Batch
