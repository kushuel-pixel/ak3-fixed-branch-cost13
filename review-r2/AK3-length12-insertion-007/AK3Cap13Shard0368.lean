import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix368 : List Int := [-6,-6,-6,1,-6,1]
private def w368_0 : List Int := [6,-1,-1,6,-1,-1,-6,-6,-6,1,-6,1]
private theorem k368_0 : ClosedSkeleton12 w368_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-6,-6,1,-6,1]
private theorem k368_1 : ClosedSkeleton12 w368_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_2 : List Int := [1,-6,1,1,-6,-1,-6,-6,-6,1,-6,1]
private theorem k368_2 : ClosedSkeleton12 w368_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_3 : List Int := [-6,-1,6,-1,6,-1,-6,-6,-6,1,-6,1]
private theorem k368_3 : ClosedSkeleton12 w368_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_4 : List Int := [1,6,6,6,6,-1,-6,-6,-6,1,-6,1]
private theorem k368_4 : ClosedSkeleton12 w368_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_5 : List Int := [-1,-1,-6,-6,1,1,-6,-6,-6,1,-6,1]
private theorem k368_5 : ClosedSkeleton12 w368_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_6 : List Int := [-6,1,-6,1,-6,1,-6,-6,-6,1,-6,1]
private theorem k368_6 : ClosedSkeleton12 w368_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_7 : List Int := [-6,-6,1,-6,-6,1,-6,-6,-6,1,-6,1]
private theorem k368_7 : ClosedSkeleton12 w368_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w368_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 28 (by decide +kernel))
private def w368_8 : List Int := [6,-1,-6,-1,6,1,-6,-6,-6,1,-6,1]
private theorem k368_8 : ClosedSkeleton12 w368_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_9 : List Int := [6,-1,6,-1,6,1,-6,-6,-6,1,-6,1]
private theorem k368_9 : ClosedSkeleton12 w368_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-6,-6,1,-6,1]
private theorem k368_10 : ClosedSkeleton12 w368_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_11 : List Int := [-6,1,6,6,-1,-6,-6,-6,-6,1,-6,1]
private theorem k368_11 : ClosedSkeleton12 w368_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_12 : List Int := [1,6,1,6,1,-6,-6,-6,-6,1,-6,1]
private theorem k368_12 : ClosedSkeleton12 w368_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_13 : List Int := [6,1,6,6,1,-6,-6,-6,-6,1,-6,1]
private theorem k368_13 : ClosedSkeleton12 w368_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-6,-6,1,-6,1]
private theorem k368_14 : ClosedSkeleton12 w368_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket368 : List (List Int) := [w368_0,w368_1,w368_2,w368_3,w368_4,w368_5,w368_6,w368_7,w368_8,w368_9,w368_10,w368_11,w368_12,w368_13,w368_14]
private theorem cov368 : dfaShardWords suffix368 6 = bucket368 := by decide +kernel
theorem close368 (v : List Int) (hv : v ∈ dfaShardWords suffix368 6) : ClosedSkeleton12 v := by
  rw [cov368] at hv
  simp only [bucket368,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k368_0
  · exact hv.symm ▸ k368_1
  · exact hv.symm ▸ k368_2
  · exact hv.symm ▸ k368_3
  · exact hv.symm ▸ k368_4
  · exact hv.symm ▸ k368_5
  · exact hv.symm ▸ k368_6
  · exact hv.symm ▸ k368_7
  · exact hv.symm ▸ k368_8
  · exact hv.symm ▸ k368_9
  · exact hv.symm ▸ k368_10
  · exact hv.symm ▸ k368_11
  · exact hv.symm ▸ k368_12
  · exact hv.symm ▸ k368_13
  · exact hv.symm ▸ k368_14
#print axioms close368
end AK3.Cost13.Batch
