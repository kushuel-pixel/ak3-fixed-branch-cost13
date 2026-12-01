import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix50 : List Int := [6,1,-6,-6,-1,-1]
private def w50_0 : List Int := [-1,-1,6,-1,-1,-1,6,1,-6,-6,-1,-1]
private theorem k50_0 : ClosedSkeleton12 w50_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_1 : List Int := [-1,6,-1,6,-1,-1,6,1,-6,-6,-1,-1]
private theorem k50_1 : ClosedSkeleton12 w50_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_1 28 (by decide +kernel))
private def w50_2 : List Int := [6,-1,-1,-6,-6,-1,6,1,-6,-6,-1,-1]
private theorem k50_2 : ClosedSkeleton12 w50_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_3 : List Int := [-6,-6,-1,-1,6,-1,6,1,-6,-6,-1,-1]
private theorem k50_3 : ClosedSkeleton12 w50_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_4 : List Int := [-1,-1,6,1,1,1,6,1,-6,-6,-1,-1]
private theorem k50_4 : ClosedSkeleton12 w50_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_4 28 (by decide +kernel))
private def w50_5 : List Int := [6,1,-6,-6,1,1,6,1,-6,-6,-1,-1]
private theorem k50_5 : ClosedSkeleton12 w50_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w50_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_5 28 (by decide +kernel))
private def w50_6 : List Int := [-1,-6,-6,-1,6,1,6,1,-6,-6,-1,-1]
private theorem k50_6 : ClosedSkeleton12 w50_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_7 : List Int := [-1,-6,-6,-6,-1,6,6,1,-6,-6,-1,-1]
private theorem k50_7 : ClosedSkeleton12 w50_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_7 28 (by decide +kernel))
private def w50_8 : List Int := [6,6,-1,6,-1,6,6,1,-6,-6,-1,-1]
private theorem k50_8 : ClosedSkeleton12 w50_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w50_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_8 28 (by decide +kernel))
private def w50_9 : List Int := [-1,6,6,6,-1,6,6,1,-6,-6,-1,-1]
private theorem k50_9 : ClosedSkeleton12 w50_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_10 : List Int := [-6,-1,6,1,1,6,6,1,-6,-6,-1,-1]
private theorem k50_10 : ClosedSkeleton12 w50_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_11 : List Int := [-1,-1,-6,-1,6,6,6,1,-6,-6,-1,-1]
private theorem k50_11 : ClosedSkeleton12 w50_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_12 : List Int := [-1,-1,-6,1,6,6,6,1,-6,-6,-1,-1]
private theorem k50_12 : ClosedSkeleton12 w50_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w50_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 28 (by decide +kernel))
def bucket50 : List (List Int) := [w50_0,w50_1,w50_2,w50_3,w50_4,w50_5,w50_6,w50_7,w50_8,w50_9,w50_10,w50_11,w50_12]
private theorem cov50 : dfaShardWords suffix50 6 = bucket50 := by decide +kernel
theorem close50 (v : List Int) (hv : v ∈ dfaShardWords suffix50 6) : ClosedSkeleton12 v := by
  rw [cov50] at hv
  simp only [bucket50,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k50_0
  · exact hv.symm ▸ k50_1
  · exact hv.symm ▸ k50_2
  · exact hv.symm ▸ k50_3
  · exact hv.symm ▸ k50_4
  · exact hv.symm ▸ k50_5
  · exact hv.symm ▸ k50_6
  · exact hv.symm ▸ k50_7
  · exact hv.symm ▸ k50_8
  · exact hv.symm ▸ k50_9
  · exact hv.symm ▸ k50_10
  · exact hv.symm ▸ k50_11
  · exact hv.symm ▸ k50_12
#print axioms close50
end AK3.Cost13.Batch
