import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix578 : List Int := [6,-1,-6,1,1,-6]
private def w578_0 : List Int := [1,6,1,6,-1,-1,6,-1,-6,1,1,-6]
private theorem k578_0 : ClosedSkeleton12 w578_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_1 : List Int := [6,1,6,6,-1,-1,6,-1,-6,1,1,-6]
private theorem k578_1 : ClosedSkeleton12 w578_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_2 : List Int := [6,6,-1,-1,-6,-1,6,-1,-6,1,1,-6]
private theorem k578_2 : ClosedSkeleton12 w578_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_3 : List Int := [-1,6,6,-1,-6,-1,6,-1,-6,1,1,-6]
private theorem k578_3 : ClosedSkeleton12 w578_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_4 : List Int := [-6,-1,-1,6,6,-1,6,-1,-6,1,1,-6]
private theorem k578_4 : ClosedSkeleton12 w578_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_5 : List Int := [-1,-6,-1,-6,1,1,6,-1,-6,1,1,-6]
private theorem k578_5 : ClosedSkeleton12 w578_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_6 : List Int := [-6,1,6,6,1,1,6,-1,-6,1,1,-6]
private theorem k578_6 : ClosedSkeleton12 w578_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_7 : List Int := [-6,-6,-1,-1,-6,1,6,-1,-6,1,1,-6]
private theorem k578_7 : ClosedSkeleton12 w578_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_8 : List Int := [1,-6,-6,1,6,1,6,-1,-6,1,1,-6]
private theorem k578_8 : ClosedSkeleton12 w578_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_9 : List Int := [6,-1,-1,6,6,1,6,-1,-6,1,1,-6]
private theorem k578_9 : ClosedSkeleton12 w578_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_10 : List Int := [6,1,6,-1,-1,6,6,-1,-6,1,1,-6]
private theorem k578_10 : ClosedSkeleton12 w578_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w578_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w578_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w578_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w578_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w578_10 28 (by decide +kernel))
private def w578_11 : List Int := [-6,-6,1,6,1,6,6,-1,-6,1,1,-6]
private theorem k578_11 : ClosedSkeleton12 w578_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_12 : List Int := [1,1,6,-1,6,6,6,-1,-6,1,1,-6]
private theorem k578_12 : ClosedSkeleton12 w578_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket578 : List (List Int) := [w578_0,w578_1,w578_2,w578_3,w578_4,w578_5,w578_6,w578_7,w578_8,w578_9,w578_10,w578_11,w578_12]
private theorem cov578 : dfaShardWords suffix578 6 = bucket578 := by decide +kernel
theorem close578 (v : List Int) (hv : v ∈ dfaShardWords suffix578 6) : ClosedSkeleton12 v := by
  rw [cov578] at hv
  simp only [bucket578,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k578_0
  · exact hv.symm ▸ k578_1
  · exact hv.symm ▸ k578_2
  · exact hv.symm ▸ k578_3
  · exact hv.symm ▸ k578_4
  · exact hv.symm ▸ k578_5
  · exact hv.symm ▸ k578_6
  · exact hv.symm ▸ k578_7
  · exact hv.symm ▸ k578_8
  · exact hv.symm ▸ k578_9
  · exact hv.symm ▸ k578_10
  · exact hv.symm ▸ k578_11
  · exact hv.symm ▸ k578_12
#print axioms close578
end AK3.Cost13.Batch
