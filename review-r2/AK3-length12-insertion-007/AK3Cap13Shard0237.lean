import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix237 : List Int := [1,1,6,6,6,-1]
private def w237_0 : List Int := [-6,-1,-6,-6,1,1,1,1,6,6,6,-1]
private theorem k237_0 : ClosedSkeleton12 w237_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_1 : List Int := [-1,6,6,1,6,1,1,1,6,6,6,-1]
private theorem k237_1 : ClosedSkeleton12 w237_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_1 28 (by decide +kernel))
private def w237_2 : List Int := [1,6,-1,-1,-1,-6,1,1,6,6,6,-1]
private theorem k237_2 : ClosedSkeleton12 w237_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_2 28 (by decide +kernel))
private def w237_3 : List Int := [-6,-6,1,6,-1,-6,1,1,6,6,6,-1]
private theorem k237_3 : ClosedSkeleton12 w237_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_3 28 (by decide +kernel))
private def w237_4 : List Int := [1,6,1,1,1,-6,1,1,6,6,6,-1]
private theorem k237_4 : ClosedSkeleton12 w237_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_4 28 (by decide +kernel))
private def w237_5 : List Int := [6,1,6,1,1,-6,1,1,6,6,6,-1]
private theorem k237_5 : ClosedSkeleton12 w237_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_6 : List Int := [-1,-1,-6,-1,-6,-6,1,1,6,6,6,-1]
private theorem k237_6 : ClosedSkeleton12 w237_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_7 : List Int := [-1,-1,-6,1,-6,-6,1,1,6,6,6,-1]
private theorem k237_7 : ClosedSkeleton12 w237_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_7 28 (by decide +kernel))
private def w237_8 : List Int := [1,-6,-1,-1,-1,6,1,1,6,6,6,-1]
private theorem k237_8 : ClosedSkeleton12 w237_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_9 : List Int := [1,-6,1,1,1,6,1,1,6,6,6,-1]
private theorem k237_9 : ClosedSkeleton12 w237_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket237 : List (List Int) := [w237_0,w237_1,w237_2,w237_3,w237_4,w237_5,w237_6,w237_7,w237_8,w237_9]
private theorem cov237 : dfaShardWords suffix237 6 = bucket237 := by decide +kernel
theorem close237 (v : List Int) (hv : v ∈ dfaShardWords suffix237 6) : ClosedSkeleton12 v := by
  rw [cov237] at hv
  simp only [bucket237,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k237_0
  · exact hv.symm ▸ k237_1
  · exact hv.symm ▸ k237_2
  · exact hv.symm ▸ k237_3
  · exact hv.symm ▸ k237_4
  · exact hv.symm ▸ k237_5
  · exact hv.symm ▸ k237_6
  · exact hv.symm ▸ k237_7
  · exact hv.symm ▸ k237_8
  · exact hv.symm ▸ k237_9
#print axioms close237
end AK3.Cost13.Batch
