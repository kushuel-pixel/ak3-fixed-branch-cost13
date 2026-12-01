import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix155 : List Int := [6,-1,-6,-6,-6,-1]
private def w155_0 : List Int := [1,6,6,-1,-1,-1,6,-1,-6,-6,-6,-1]
private theorem k155_0 : ClosedSkeleton12 w155_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_1 : List Int := [-1,-1,6,6,-1,-1,6,-1,-6,-6,-6,-1]
private theorem k155_1 : ClosedSkeleton12 w155_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w155_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w155_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w155_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w155_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w155_1 28 (by decide +kernel))
private def w155_2 : List Int := [-6,-1,6,-1,-6,-1,6,-1,-6,-6,-6,-1]
private theorem k155_2 : ClosedSkeleton12 w155_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_3 : List Int := [1,-6,-6,-6,-6,-1,6,-1,-6,-6,-6,-1]
private theorem k155_3 : ClosedSkeleton12 w155_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_4 : List Int := [6,1,6,-1,6,-1,6,-1,-6,-6,-6,-1]
private theorem k155_4 : ClosedSkeleton12 w155_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_5 : List Int := [1,6,6,1,1,1,6,-1,-6,-6,-6,-1]
private theorem k155_5 : ClosedSkeleton12 w155_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_6 : List Int := [-1,-1,6,6,1,1,6,-1,-6,-6,-6,-1]
private theorem k155_6 : ClosedSkeleton12 w155_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_7 : List Int := [-6,-1,6,-1,-6,1,6,-1,-6,-6,-6,-1]
private theorem k155_7 : ClosedSkeleton12 w155_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_8 : List Int := [1,-6,-6,-6,-6,1,6,-1,-6,-6,-6,-1]
private theorem k155_8 : ClosedSkeleton12 w155_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_9 : List Int := [6,1,6,-1,6,1,6,-1,-6,-6,-6,-1]
private theorem k155_9 : ClosedSkeleton12 w155_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_10 : List Int := [6,1,-6,-6,-1,6,6,-1,-6,-6,-6,-1]
private theorem k155_10 : ClosedSkeleton12 w155_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_11 : List Int := [-1,6,-1,6,1,6,6,-1,-6,-6,-6,-1]
private theorem k155_11 : ClosedSkeleton12 w155_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_12 : List Int := [1,1,1,1,6,6,6,-1,-6,-6,-6,-1]
private theorem k155_12 : ClosedSkeleton12 w155_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket155 : List (List Int) := [w155_0,w155_1,w155_2,w155_3,w155_4,w155_5,w155_6,w155_7,w155_8,w155_9,w155_10,w155_11,w155_12]
private theorem cov155 : dfaShardWords suffix155 6 = bucket155 := by decide +kernel
theorem close155 (v : List Int) (hv : v ∈ dfaShardWords suffix155 6) : ClosedSkeleton12 v := by
  rw [cov155] at hv
  simp only [bucket155,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k155_0
  · exact hv.symm ▸ k155_1
  · exact hv.symm ▸ k155_2
  · exact hv.symm ▸ k155_3
  · exact hv.symm ▸ k155_4
  · exact hv.symm ▸ k155_5
  · exact hv.symm ▸ k155_6
  · exact hv.symm ▸ k155_7
  · exact hv.symm ▸ k155_8
  · exact hv.symm ▸ k155_9
  · exact hv.symm ▸ k155_10
  · exact hv.symm ▸ k155_11
  · exact hv.symm ▸ k155_12
#print axioms close155
end AK3.Cost13.Batch
