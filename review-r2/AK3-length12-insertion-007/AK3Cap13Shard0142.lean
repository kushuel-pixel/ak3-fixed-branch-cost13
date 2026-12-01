import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix142 : List Int := [1,6,-1,-6,-6,-1]
private def w142_0 : List Int := [-6,-1,-1,-6,1,1,1,6,-1,-6,-6,-1]
private theorem k142_0 : ClosedSkeleton12 w142_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_1 : List Int := [6,-1,-6,-1,-6,1,1,6,-1,-6,-6,-1]
private theorem k142_1 : ClosedSkeleton12 w142_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_1 28 (by decide +kernel))
private def w142_2 : List Int := [6,-1,6,-1,-6,1,1,6,-1,-6,-6,-1]
private theorem k142_2 : ClosedSkeleton12 w142_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_3 : List Int := [1,6,-1,-1,6,1,1,6,-1,-6,-6,-1]
private theorem k142_3 : ClosedSkeleton12 w142_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w142_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_3 28 (by decide +kernel))
private def w142_4 : List Int := [-6,-6,1,6,6,1,1,6,-1,-6,-6,-1]
private theorem k142_4 : ClosedSkeleton12 w142_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w142_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_4 28 (by decide +kernel))
private def w142_5 : List Int := [-6,-1,6,6,-1,-6,1,6,-1,-6,-6,-1]
private theorem k142_5 : ClosedSkeleton12 w142_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_6 : List Int := [1,1,6,1,1,-6,1,6,-1,-6,-6,-1]
private theorem k142_6 : ClosedSkeleton12 w142_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_7 : List Int := [-1,6,1,-6,1,-6,1,6,-1,-6,-6,-1]
private theorem k142_7 : ClosedSkeleton12 w142_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_8 : List Int := [-1,6,1,6,1,-6,1,6,-1,-6,-6,-1]
private theorem k142_8 : ClosedSkeleton12 w142_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_9 : List Int := [1,-6,-6,-1,-6,-6,1,6,-1,-6,-6,-1]
private theorem k142_9 : ClosedSkeleton12 w142_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_10 : List Int := [1,-6,-1,-6,-1,6,1,6,-1,-6,-6,-1]
private theorem k142_10 : ClosedSkeleton12 w142_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_11 : List Int := [1,-6,1,-6,-1,6,1,6,-1,-6,-6,-1]
private theorem k142_11 : ClosedSkeleton12 w142_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_12 : List Int := [-1,-1,6,1,1,6,1,6,-1,-6,-6,-1]
private theorem k142_12 : ClosedSkeleton12 w142_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_13 : List Int := [6,1,-6,-6,1,6,1,6,-1,-6,-6,-1]
private theorem k142_13 : ClosedSkeleton12 w142_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_14 : List Int := [-1,-6,-6,-1,6,6,1,6,-1,-6,-6,-1]
private theorem k142_14 : ClosedSkeleton12 w142_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket142 : List (List Int) := [w142_0,w142_1,w142_2,w142_3,w142_4,w142_5,w142_6,w142_7,w142_8,w142_9,w142_10,w142_11,w142_12,w142_13,w142_14]
private theorem cov142 : dfaShardWords suffix142 6 = bucket142 := by decide +kernel
theorem close142 (v : List Int) (hv : v ∈ dfaShardWords suffix142 6) : ClosedSkeleton12 v := by
  rw [cov142] at hv
  simp only [bucket142,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k142_0
  · exact hv.symm ▸ k142_1
  · exact hv.symm ▸ k142_2
  · exact hv.symm ▸ k142_3
  · exact hv.symm ▸ k142_4
  · exact hv.symm ▸ k142_5
  · exact hv.symm ▸ k142_6
  · exact hv.symm ▸ k142_7
  · exact hv.symm ▸ k142_8
  · exact hv.symm ▸ k142_9
  · exact hv.symm ▸ k142_10
  · exact hv.symm ▸ k142_11
  · exact hv.symm ▸ k142_12
  · exact hv.symm ▸ k142_13
  · exact hv.symm ▸ k142_14
#print axioms close142
end AK3.Cost13.Batch
