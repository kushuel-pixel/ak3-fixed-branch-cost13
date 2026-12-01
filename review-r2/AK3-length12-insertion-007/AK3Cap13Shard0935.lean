import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix935 : List Int := [-6,-6,-6,1,6,6]
private def w935_0 : List Int := [-1,6,1,-6,-1,-1,-6,-6,-6,1,6,6]
private theorem k935_0 : ClosedSkeleton12 w935_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_1 : List Int := [-1,6,1,6,-1,-1,-6,-6,-6,1,6,6]
private theorem k935_1 : ClosedSkeleton12 w935_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_2 : List Int := [6,6,1,1,-6,-1,-6,-6,-6,1,6,6]
private theorem k935_2 : ClosedSkeleton12 w935_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_3 : List Int := [-1,-1,-1,-1,6,-1,-6,-6,-6,1,6,6]
private theorem k935_3 : ClosedSkeleton12 w935_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_4 : List Int := [-6,1,1,6,6,-1,-6,-6,-6,1,6,6]
private theorem k935_4 : ClosedSkeleton12 w935_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_5 : List Int := [-6,-1,6,6,1,1,-6,-6,-6,1,6,6]
private theorem k935_5 : ClosedSkeleton12 w935_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w935_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w935_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w935_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w935_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w935_5 28 (by decide +kernel))
private def w935_6 : List Int := [-1,-6,-6,1,-6,1,-6,-6,-6,1,6,6]
private theorem k935_6 : ClosedSkeleton12 w935_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_7 : List Int := [-1,-6,-6,1,6,1,-6,-6,-6,1,6,6]
private theorem k935_7 : ClosedSkeleton12 w935_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_8 : List Int := [6,1,6,-1,-1,-6,-6,-6,-6,1,6,6]
private theorem k935_8 : ClosedSkeleton12 w935_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_9 : List Int := [-6,-6,1,6,1,-6,-6,-6,-6,1,6,6]
private theorem k935_9 : ClosedSkeleton12 w935_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_10 : List Int := [-1,6,-1,-6,-6,-6,-6,-6,-6,1,6,6]
private theorem k935_10 : ClosedSkeleton12 w935_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket935 : List (List Int) := [w935_0,w935_1,w935_2,w935_3,w935_4,w935_5,w935_6,w935_7,w935_8,w935_9,w935_10]
private theorem cov935 : dfaShardWords suffix935 6 = bucket935 := by decide +kernel
theorem close935 (v : List Int) (hv : v ∈ dfaShardWords suffix935 6) : ClosedSkeleton12 v := by
  rw [cov935] at hv
  simp only [bucket935,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k935_0
  · exact hv.symm ▸ k935_1
  · exact hv.symm ▸ k935_2
  · exact hv.symm ▸ k935_3
  · exact hv.symm ▸ k935_4
  · exact hv.symm ▸ k935_5
  · exact hv.symm ▸ k935_6
  · exact hv.symm ▸ k935_7
  · exact hv.symm ▸ k935_8
  · exact hv.symm ▸ k935_9
  · exact hv.symm ▸ k935_10
#print axioms close935
end AK3.Cost13.Batch
