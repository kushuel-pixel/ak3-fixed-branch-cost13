import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix21 : List Int := [1,1,6,-1,-1,-1]
private def w21_0 : List Int := [-1,-1,-1,-1,-6,1,1,1,6,-1,-1,-1]
private theorem k21_0 : ClosedSkeleton12 w21_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w21_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_0 28 (by decide +kernel))
private def w21_1 : List Int := [-6,-1,6,-1,-1,-6,1,1,6,-1,-1,-1]
private theorem k21_1 : ClosedSkeleton12 w21_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_2 : List Int := [1,-6,-6,-6,-1,-6,1,1,6,-1,-1,-1]
private theorem k21_2 : ClosedSkeleton12 w21_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w21_2,4) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 28 (by decide +kernel))
private def w21_3 : List Int := [1,6,6,6,-1,-6,1,1,6,-1,-1,-1]
private theorem k21_3 : ClosedSkeleton12 w21_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_4 : List Int := [-1,-6,-6,-6,1,-6,1,1,6,-1,-1,-1]
private theorem k21_4 : ClosedSkeleton12 w21_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_4 28 (by decide +kernel))
private def w21_5 : List Int := [6,6,-1,6,1,-6,1,1,6,-1,-1,-1]
private theorem k21_5 : ClosedSkeleton12 w21_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_6 : List Int := [-1,6,6,6,1,-6,1,1,6,-1,-1,-1]
private theorem k21_6 : ClosedSkeleton12 w21_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_7 : List Int := [6,-1,-1,-1,-6,-6,1,1,6,-1,-1,-1]
private theorem k21_7 : ClosedSkeleton12 w21_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_8 : List Int := [6,1,1,1,-6,-6,1,1,6,-1,-1,-1]
private theorem k21_8 : ClosedSkeleton12 w21_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_9 : List Int := [-1,-6,1,-6,-6,-6,1,1,6,-1,-1,-1]
private theorem k21_9 : ClosedSkeleton12 w21_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_9 28 (by decide +kernel))
private def w21_10 : List Int := [6,-1,-6,-1,-1,6,1,1,6,-1,-1,-1]
private theorem k21_10 : ClosedSkeleton12 w21_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_11 : List Int := [6,-1,6,-1,-1,6,1,1,6,-1,-1,-1]
private theorem k21_11 : ClosedSkeleton12 w21_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_12 : List Int := [-6,-6,-1,-6,1,6,1,1,6,-1,-1,-1]
private theorem k21_12 : ClosedSkeleton12 w21_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_13 : List Int := [-6,-6,-1,6,1,6,1,1,6,-1,-1,-1]
private theorem k21_13 : ClosedSkeleton12 w21_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_14 : List Int := [-1,-6,1,6,6,6,1,1,6,-1,-1,-1]
private theorem k21_14 : ClosedSkeleton12 w21_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket21 : List (List Int) := [w21_0,w21_1,w21_2,w21_3,w21_4,w21_5,w21_6,w21_7,w21_8,w21_9,w21_10,w21_11,w21_12,w21_13,w21_14]
private theorem cov21 : dfaShardWords suffix21 6 = bucket21 := by decide +kernel
theorem close21 (v : List Int) (hv : v ∈ dfaShardWords suffix21 6) : ClosedSkeleton12 v := by
  rw [cov21] at hv
  simp only [bucket21,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k21_0
  · exact hv.symm ▸ k21_1
  · exact hv.symm ▸ k21_2
  · exact hv.symm ▸ k21_3
  · exact hv.symm ▸ k21_4
  · exact hv.symm ▸ k21_5
  · exact hv.symm ▸ k21_6
  · exact hv.symm ▸ k21_7
  · exact hv.symm ▸ k21_8
  · exact hv.symm ▸ k21_9
  · exact hv.symm ▸ k21_10
  · exact hv.symm ▸ k21_11
  · exact hv.symm ▸ k21_12
  · exact hv.symm ▸ k21_13
  · exact hv.symm ▸ k21_14
#print axioms close21
end AK3.Cost13.Batch
