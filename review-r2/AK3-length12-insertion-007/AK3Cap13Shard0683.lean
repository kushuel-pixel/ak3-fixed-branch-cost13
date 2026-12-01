import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix683 : List Int := [6,6,1,1,-6,-6]
private def w683_0 : List Int := [-1,-6,-6,-6,-1,-1,6,6,1,1,-6,-6]
private theorem k683_0 : ClosedSkeleton12 w683_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_1 : List Int := [6,6,-1,6,-1,-1,6,6,1,1,-6,-6]
private theorem k683_1 : ClosedSkeleton12 w683_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_2 : List Int := [-1,6,6,6,-1,-1,6,6,1,1,-6,-6]
private theorem k683_2 : ClosedSkeleton12 w683_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_3 : List Int := [1,-6,-1,-6,-6,-1,6,6,1,1,-6,-6]
private theorem k683_3 : ClosedSkeleton12 w683_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_4 : List Int := [1,-6,1,-6,-6,-1,6,6,1,1,-6,-6]
private theorem k683_4 : ClosedSkeleton12 w683_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w683_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w683_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w683_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_4 28 (by decide +kernel))
private def w683_5 : List Int := [-1,-1,-6,-1,6,-1,6,6,1,1,-6,-6]
private theorem k683_5 : ClosedSkeleton12 w683_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_6 : List Int := [-1,-1,-6,1,6,-1,6,6,1,1,-6,-6]
private theorem k683_6 : ClosedSkeleton12 w683_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_7 : List Int := [1,-6,-6,-6,1,1,6,6,1,1,-6,-6]
private theorem k683_7 : ClosedSkeleton12 w683_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_8 : List Int := [1,6,6,6,1,1,6,6,1,1,-6,-6]
private theorem k683_8 : ClosedSkeleton12 w683_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w683_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 28 (by decide +kernel))
private def w683_9 : List Int := [6,6,-1,-1,-1,6,6,6,1,1,-6,-6]
private theorem k683_9 : ClosedSkeleton12 w683_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_10 : List Int := [-1,6,6,-1,-1,6,6,6,1,1,-6,-6]
private theorem k683_10 : ClosedSkeleton12 w683_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_11 : List Int := [6,6,1,1,1,6,6,6,1,1,-6,-6]
private theorem k683_11 : ClosedSkeleton12 w683_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_12 : List Int := [1,1,6,6,1,6,6,6,1,1,-6,-6]
private theorem k683_12 : ClosedSkeleton12 w683_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_13 : List Int := [6,-1,-6,1,6,6,6,6,1,1,-6,-6]
private theorem k683_13 : ClosedSkeleton12 w683_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w683_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 28 (by decide +kernel))
private def w683_14 : List Int := [6,-1,6,1,6,6,6,6,1,1,-6,-6]
private theorem k683_14 : ClosedSkeleton12 w683_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_15 : List Int := [-1,-1,-1,6,6,6,6,6,1,1,-6,-6]
private theorem k683_15 : ClosedSkeleton12 w683_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_16 : List Int := [1,1,1,6,6,6,6,6,1,1,-6,-6]
private theorem k683_16 : ClosedSkeleton12 w683_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket683 : List (List Int) := [w683_0,w683_1,w683_2,w683_3,w683_4,w683_5,w683_6,w683_7,w683_8,w683_9,w683_10,w683_11,w683_12,w683_13,w683_14,w683_15,w683_16]
private theorem cov683 : dfaShardWords suffix683 6 = bucket683 := by decide +kernel
theorem close683 (v : List Int) (hv : v ∈ dfaShardWords suffix683 6) : ClosedSkeleton12 v := by
  rw [cov683] at hv
  simp only [bucket683,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k683_0
  · exact hv.symm ▸ k683_1
  · exact hv.symm ▸ k683_2
  · exact hv.symm ▸ k683_3
  · exact hv.symm ▸ k683_4
  · exact hv.symm ▸ k683_5
  · exact hv.symm ▸ k683_6
  · exact hv.symm ▸ k683_7
  · exact hv.symm ▸ k683_8
  · exact hv.symm ▸ k683_9
  · exact hv.symm ▸ k683_10
  · exact hv.symm ▸ k683_11
  · exact hv.symm ▸ k683_12
  · exact hv.symm ▸ k683_13
  · exact hv.symm ▸ k683_14
  · exact hv.symm ▸ k683_15
  · exact hv.symm ▸ k683_16
#print axioms close683
end AK3.Cost13.Batch
