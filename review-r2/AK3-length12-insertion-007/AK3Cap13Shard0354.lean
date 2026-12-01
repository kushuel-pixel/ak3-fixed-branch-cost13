import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix354 : List Int := [-1,-6,1,1,-6,1]
private def w354_0 : List Int := [-6,-6,1,-6,-1,-1,-1,-6,1,1,-6,1]
private theorem k354_0 : ClosedSkeleton12 w354_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_1 : List Int := [1,1,-6,-1,-6,-1,-1,-6,1,1,-6,1]
private theorem k354_1 : ClosedSkeleton12 w354_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_1 28 (by decide +kernel))
private def w354_2 : List Int := [-1,-6,-1,6,6,-1,-1,-6,1,1,-6,1]
private theorem k354_2 : ClosedSkeleton12 w354_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_2 28 (by decide +kernel))
private def w354_3 : List Int := [-6,1,1,-6,-1,-6,-1,-6,1,1,-6,1]
private theorem k354_3 : ClosedSkeleton12 w354_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 28 (by decide +kernel))
private def w354_4 : List Int := [1,1,-6,-6,-1,-6,-1,-6,1,1,-6,1]
private theorem k354_4 : ClosedSkeleton12 w354_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_5 : List Int := [-1,-6,-6,1,1,-6,-1,-6,1,1,-6,1]
private theorem k354_5 : ClosedSkeleton12 w354_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_6 : List Int := [1,6,1,1,-6,-6,-1,-6,1,1,-6,1]
private theorem k354_6 : ClosedSkeleton12 w354_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_7 : List Int := [6,1,6,1,-6,-6,-1,-6,1,1,-6,1]
private theorem k354_7 : ClosedSkeleton12 w354_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_7 28 (by decide +kernel))
private def w354_8 : List Int := [-1,-1,-6,-6,-1,6,-1,-6,1,1,-6,1]
private theorem k354_8 : ClosedSkeleton12 w354_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_9 : List Int := [1,-6,-6,1,1,6,-1,-6,1,1,-6,1]
private theorem k354_9 : ClosedSkeleton12 w354_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_10 : List Int := [6,-1,-1,6,1,6,-1,-6,1,1,-6,1]
private theorem k354_10 : ClosedSkeleton12 w354_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_11 : List Int := [-6,-1,-6,-1,6,6,-1,-6,1,1,-6,1]
private theorem k354_11 : ClosedSkeleton12 w354_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_12 : List Int := [-1,6,1,1,6,6,-1,-6,1,1,-6,1]
private theorem k354_12 : ClosedSkeleton12 w354_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_12 28 (by decide +kernel))
def bucket354 : List (List Int) := [w354_0,w354_1,w354_2,w354_3,w354_4,w354_5,w354_6,w354_7,w354_8,w354_9,w354_10,w354_11,w354_12]
private theorem cov354 : dfaShardWords suffix354 6 = bucket354 := by decide +kernel
theorem close354 (v : List Int) (hv : v ∈ dfaShardWords suffix354 6) : ClosedSkeleton12 v := by
  rw [cov354] at hv
  simp only [bucket354,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k354_0
  · exact hv.symm ▸ k354_1
  · exact hv.symm ▸ k354_2
  · exact hv.symm ▸ k354_3
  · exact hv.symm ▸ k354_4
  · exact hv.symm ▸ k354_5
  · exact hv.symm ▸ k354_6
  · exact hv.symm ▸ k354_7
  · exact hv.symm ▸ k354_8
  · exact hv.symm ▸ k354_9
  · exact hv.symm ▸ k354_10
  · exact hv.symm ▸ k354_11
  · exact hv.symm ▸ k354_12
#print axioms close354
end AK3.Cost13.Batch
