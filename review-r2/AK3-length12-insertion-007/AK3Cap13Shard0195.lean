import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix195 : List Int := [-1,6,1,1,6,-1]
private def w195_0 : List Int := [6,1,-6,-1,-1,-1,-1,6,1,1,6,-1]
private theorem k195_0 : ClosedSkeleton12 w195_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w195_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 28 (by decide +kernel))
private def w195_1 : List Int := [6,6,1,-6,-1,-1,-1,6,1,1,6,-1]
private theorem k195_1 : ClosedSkeleton12 w195_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_2 : List Int := [1,1,6,-1,-6,-1,-1,6,1,1,6,-1]
private theorem k195_2 : ClosedSkeleton12 w195_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_3 : List Int := [1,6,-1,-6,-6,-1,-1,6,1,1,6,-1]
private theorem k195_3 : ClosedSkeleton12 w195_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_4 : List Int := [-1,-1,6,-1,6,-1,-1,6,1,1,6,-1]
private theorem k195_4 : ClosedSkeleton12 w195_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_5 : List Int := [-1,6,-1,6,6,-1,-1,6,1,1,6,-1]
private theorem k195_5 : ClosedSkeleton12 w195_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_6 : List Int := [6,1,1,-6,-1,-6,-1,6,1,1,6,-1]
private theorem k195_6 : ClosedSkeleton12 w195_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_6 28 (by decide +kernel))
private def w195_7 : List Int := [6,1,1,6,-1,-6,-1,6,1,1,6,-1]
private theorem k195_7 : ClosedSkeleton12 w195_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_8 : List Int := [6,6,6,6,1,-6,-1,6,1,1,6,-1]
private theorem k195_8 : ClosedSkeleton12 w195_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_9 : List Int := [1,6,-1,-1,-6,-6,-1,6,1,1,6,-1]
private theorem k195_9 : ClosedSkeleton12 w195_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_10 : List Int := [1,-6,-6,-1,-1,6,-1,6,1,1,6,-1]
private theorem k195_10 : ClosedSkeleton12 w195_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_11 : List Int := [-1,-1,-6,-6,1,6,-1,6,1,1,6,-1]
private theorem k195_11 : ClosedSkeleton12 w195_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_12 : List Int := [6,-1,-6,-1,6,6,-1,6,1,1,6,-1]
private theorem k195_12 : ClosedSkeleton12 w195_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w195_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_12 28 (by decide +kernel))
private def w195_13 : List Int := [6,-1,6,-1,6,6,-1,6,1,1,6,-1]
private theorem k195_13 : ClosedSkeleton12 w195_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket195 : List (List Int) := [w195_0,w195_1,w195_2,w195_3,w195_4,w195_5,w195_6,w195_7,w195_8,w195_9,w195_10,w195_11,w195_12,w195_13]
private theorem cov195 : dfaShardWords suffix195 6 = bucket195 := by decide +kernel
theorem close195 (v : List Int) (hv : v ∈ dfaShardWords suffix195 6) : ClosedSkeleton12 v := by
  rw [cov195] at hv
  simp only [bucket195,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k195_0
  · exact hv.symm ▸ k195_1
  · exact hv.symm ▸ k195_2
  · exact hv.symm ▸ k195_3
  · exact hv.symm ▸ k195_4
  · exact hv.symm ▸ k195_5
  · exact hv.symm ▸ k195_6
  · exact hv.symm ▸ k195_7
  · exact hv.symm ▸ k195_8
  · exact hv.symm ▸ k195_9
  · exact hv.symm ▸ k195_10
  · exact hv.symm ▸ k195_11
  · exact hv.symm ▸ k195_12
  · exact hv.symm ▸ k195_13
#print axioms close195
end AK3.Cost13.Batch
