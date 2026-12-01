import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix561 : List Int := [1,1,6,6,-1,-6]
private def w561_0 : List Int := [-6,1,1,-6,1,1,1,1,6,6,-1,-6]
private theorem k561_0 : ClosedSkeleton12 w561_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_1 : List Int := [1,1,-6,-6,1,1,1,1,6,6,-1,-6]
private theorem k561_1 : ClosedSkeleton12 w561_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_2 : List Int := [-1,6,-1,-1,-6,1,1,1,6,6,-1,-6]
private theorem k561_2 : ClosedSkeleton12 w561_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_3 : List Int := [-6,-1,-6,1,-6,1,1,1,6,6,-1,-6]
private theorem k561_3 : ClosedSkeleton12 w561_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_4 : List Int := [-1,6,-1,-1,6,1,1,1,6,6,-1,-6]
private theorem k561_4 : ClosedSkeleton12 w561_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_5 : List Int := [-6,-1,-6,1,6,1,1,1,6,6,-1,-6]
private theorem k561_5 : ClosedSkeleton12 w561_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_6 : List Int := [1,-6,-1,-6,-1,-6,1,1,6,6,-1,-6]
private theorem k561_6 : ClosedSkeleton12 w561_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_7 : List Int := [1,-6,1,-6,-1,-6,1,1,6,6,-1,-6]
private theorem k561_7 : ClosedSkeleton12 w561_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_8 : List Int := [-1,-1,6,1,1,-6,1,1,6,6,-1,-6]
private theorem k561_8 : ClosedSkeleton12 w561_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_9 : List Int := [6,1,-6,-6,1,-6,1,1,6,6,-1,-6]
private theorem k561_9 : ClosedSkeleton12 w561_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w561_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w561_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w561_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w561_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w561_9 28 (by decide +kernel))
private def w561_10 : List Int := [-1,-6,-1,-6,-1,6,1,1,6,6,-1,-6]
private theorem k561_10 : ClosedSkeleton12 w561_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_11 : List Int := [-6,1,6,6,-1,6,1,1,6,6,-1,-6]
private theorem k561_11 : ClosedSkeleton12 w561_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_12 : List Int := [1,6,1,6,1,6,1,1,6,6,-1,-6]
private theorem k561_12 : ClosedSkeleton12 w561_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_13 : List Int := [6,1,6,6,1,6,1,1,6,6,-1,-6]
private theorem k561_13 : ClosedSkeleton12 w561_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_14 : List Int := [1,-6,-6,-1,6,6,1,1,6,6,-1,-6]
private theorem k561_14 : ClosedSkeleton12 w561_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket561 : List (List Int) := [w561_0,w561_1,w561_2,w561_3,w561_4,w561_5,w561_6,w561_7,w561_8,w561_9,w561_10,w561_11,w561_12,w561_13,w561_14]
private theorem cov561 : dfaShardWords suffix561 6 = bucket561 := by decide +kernel
theorem close561 (v : List Int) (hv : v ∈ dfaShardWords suffix561 6) : ClosedSkeleton12 v := by
  rw [cov561] at hv
  simp only [bucket561,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k561_0
  · exact hv.symm ▸ k561_1
  · exact hv.symm ▸ k561_2
  · exact hv.symm ▸ k561_3
  · exact hv.symm ▸ k561_4
  · exact hv.symm ▸ k561_5
  · exact hv.symm ▸ k561_6
  · exact hv.symm ▸ k561_7
  · exact hv.symm ▸ k561_8
  · exact hv.symm ▸ k561_9
  · exact hv.symm ▸ k561_10
  · exact hv.symm ▸ k561_11
  · exact hv.symm ▸ k561_12
  · exact hv.symm ▸ k561_13
  · exact hv.symm ▸ k561_14
#print axioms close561
end AK3.Cost13.Batch
