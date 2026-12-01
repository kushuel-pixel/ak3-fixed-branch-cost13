import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix560 : List Int := [6,-1,6,6,-1,-6]
private def w560_0 : List Int := [-6,-6,1,-6,-1,-1,6,-1,6,6,-1,-6]
private theorem k560_0 : ClosedSkeleton12 w560_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_0 28 (by decide +kernel))
private def w560_1 : List Int := [1,1,-6,-1,-6,-1,6,-1,6,6,-1,-6]
private theorem k560_1 : ClosedSkeleton12 w560_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_2 : List Int := [-1,-6,-1,6,6,-1,6,-1,6,6,-1,-6]
private theorem k560_2 : ClosedSkeleton12 w560_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_3 : List Int := [6,6,1,-6,1,1,6,-1,6,6,-1,-6]
private theorem k560_3 : ClosedSkeleton12 w560_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 28 (by decide +kernel))
private def w560_4 : List Int := [1,6,1,-6,-6,1,6,-1,6,6,-1,-6]
private theorem k560_4 : ClosedSkeleton12 w560_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_5 : List Int := [-1,-1,6,1,6,1,6,-1,6,6,-1,-6]
private theorem k560_5 : ClosedSkeleton12 w560_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_6 : List Int := [-1,-1,-6,-6,-1,6,6,-1,6,6,-1,-6]
private theorem k560_6 : ClosedSkeleton12 w560_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 28 (by decide +kernel))
private def w560_7 : List Int := [1,-6,-6,1,1,6,6,-1,6,6,-1,-6]
private theorem k560_7 : ClosedSkeleton12 w560_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_8 : List Int := [6,-1,-1,6,1,6,6,-1,6,6,-1,-6]
private theorem k560_8 : ClosedSkeleton12 w560_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_8 28 (by decide +kernel))
private def w560_9 : List Int := [-6,-1,-6,-1,6,6,6,-1,6,6,-1,-6]
private theorem k560_9 : ClosedSkeleton12 w560_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_10 : List Int := [-1,6,1,1,6,6,6,-1,6,6,-1,-6]
private theorem k560_10 : ClosedSkeleton12 w560_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_10 28 (by decide +kernel))
def bucket560 : List (List Int) := [w560_0,w560_1,w560_2,w560_3,w560_4,w560_5,w560_6,w560_7,w560_8,w560_9,w560_10]
private theorem cov560 : dfaShardWords suffix560 6 = bucket560 := by decide +kernel
theorem close560 (v : List Int) (hv : v ∈ dfaShardWords suffix560 6) : ClosedSkeleton12 v := by
  rw [cov560] at hv
  simp only [bucket560,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k560_0
  · exact hv.symm ▸ k560_1
  · exact hv.symm ▸ k560_2
  · exact hv.symm ▸ k560_3
  · exact hv.symm ▸ k560_4
  · exact hv.symm ▸ k560_5
  · exact hv.symm ▸ k560_6
  · exact hv.symm ▸ k560_7
  · exact hv.symm ▸ k560_8
  · exact hv.symm ▸ k560_9
  · exact hv.symm ▸ k560_10
#print axioms close560
end AK3.Cost13.Batch
