import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix169 : List Int := [1,6,-1,-1,6,-1]
private def w169_0 : List Int := [6,6,-1,-6,1,1,1,6,-1,-1,6,-1]
private theorem k169_0 : ClosedSkeleton12 w169_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_1 : List Int := [1,1,6,1,-6,1,1,6,-1,-1,6,-1]
private theorem k169_1 : ClosedSkeleton12 w169_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_2 : List Int := [-1,6,1,-6,-6,1,1,6,-1,-1,6,-1]
private theorem k169_2 : ClosedSkeleton12 w169_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_3 : List Int := [1,1,6,1,6,1,1,6,-1,-1,6,-1]
private theorem k169_3 : ClosedSkeleton12 w169_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_4 : List Int := [-1,6,1,6,6,1,1,6,-1,-1,6,-1]
private theorem k169_4 : ClosedSkeleton12 w169_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_5 : List Int := [-1,-1,-6,-6,-1,-6,1,6,-1,-1,6,-1]
private theorem k169_5 : ClosedSkeleton12 w169_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_6 : List Int := [1,-6,-6,1,1,-6,1,6,-1,-1,6,-1]
private theorem k169_6 : ClosedSkeleton12 w169_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w169_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w169_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_6 28 (by decide +kernel))
private def w169_7 : List Int := [6,-1,-1,6,1,-6,1,6,-1,-1,6,-1]
private theorem k169_7 : ClosedSkeleton12 w169_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_8 : List Int := [-6,1,-6,-1,-6,-6,1,6,-1,-1,6,-1]
private theorem k169_8 : ClosedSkeleton12 w169_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_9 : List Int := [6,1,-6,1,-6,-6,1,6,-1,-1,6,-1]
private theorem k169_9 : ClosedSkeleton12 w169_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_10 : List Int := [-6,-1,-1,-6,-1,6,1,6,-1,-1,6,-1]
private theorem k169_10 : ClosedSkeleton12 w169_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w169_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w169_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_10 28 (by decide +kernel))
private def w169_11 : List Int := [6,-1,-1,-6,1,6,1,6,-1,-1,6,-1]
private theorem k169_11 : ClosedSkeleton12 w169_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w169_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 28 (by decide +kernel))
private def w169_12 : List Int := [1,6,1,1,6,6,1,6,-1,-1,6,-1]
private theorem k169_12 : ClosedSkeleton12 w169_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_13 : List Int := [6,1,6,1,6,6,1,6,-1,-1,6,-1]
private theorem k169_13 : ClosedSkeleton12 w169_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket169 : List (List Int) := [w169_0,w169_1,w169_2,w169_3,w169_4,w169_5,w169_6,w169_7,w169_8,w169_9,w169_10,w169_11,w169_12,w169_13]
private theorem cov169 : dfaShardWords suffix169 6 = bucket169 := by decide +kernel
theorem close169 (v : List Int) (hv : v ∈ dfaShardWords suffix169 6) : ClosedSkeleton12 v := by
  rw [cov169] at hv
  simp only [bucket169,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k169_0
  · exact hv.symm ▸ k169_1
  · exact hv.symm ▸ k169_2
  · exact hv.symm ▸ k169_3
  · exact hv.symm ▸ k169_4
  · exact hv.symm ▸ k169_5
  · exact hv.symm ▸ k169_6
  · exact hv.symm ▸ k169_7
  · exact hv.symm ▸ k169_8
  · exact hv.symm ▸ k169_9
  · exact hv.symm ▸ k169_10
  · exact hv.symm ▸ k169_11
  · exact hv.symm ▸ k169_12
  · exact hv.symm ▸ k169_13
#print axioms close169
end AK3.Cost13.Batch
