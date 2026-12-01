import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix249 : List Int := [-1,6,1,1,1,1]
private def w249_0 : List Int := [1,6,6,-1,-1,-1,-1,6,1,1,1,1]
private theorem k249_0 : ClosedSkeleton12 w249_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_1 : List Int := [-1,-1,6,6,-1,-1,-1,6,1,1,1,1]
private theorem k249_1 : ClosedSkeleton12 w249_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 28 (by decide +kernel))
private def w249_2 : List Int := [-6,-1,6,-1,-6,-1,-1,6,1,1,1,1]
private theorem k249_2 : ClosedSkeleton12 w249_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_3 : List Int := [1,-6,-6,-6,-6,-1,-1,6,1,1,1,1]
private theorem k249_3 : ClosedSkeleton12 w249_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_4 : List Int := [6,1,6,-1,6,-1,-1,6,1,1,1,1]
private theorem k249_4 : ClosedSkeleton12 w249_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_5 : List Int := [-6,-6,-6,-1,-1,-6,-1,6,1,1,1,1]
private theorem k249_5 : ClosedSkeleton12 w249_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_5 28 (by decide +kernel))
private def w249_6 : List Int := [6,6,6,-1,-1,-6,-1,6,1,1,1,1]
private theorem k249_6 : ClosedSkeleton12 w249_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_6 28 (by decide +kernel))
private def w249_7 : List Int := [-6,-1,-6,-6,-1,-6,-1,6,1,1,1,1]
private theorem k249_7 : ClosedSkeleton12 w249_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_8 : List Int := [-1,-6,1,6,1,-6,-1,6,1,1,1,1]
private theorem k249_8 : ClosedSkeleton12 w249_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_9 : List Int := [-1,-1,-6,-6,-6,-6,-1,6,1,1,1,1]
private theorem k249_9 : ClosedSkeleton12 w249_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_10 : List Int := [6,1,-6,-6,-1,6,-1,6,1,1,1,1]
private theorem k249_10 : ClosedSkeleton12 w249_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_10 28 (by decide +kernel))
private def w249_11 : List Int := [-1,6,-1,6,1,6,-1,6,1,1,1,1]
private theorem k249_11 : ClosedSkeleton12 w249_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_12 : List Int := [1,1,1,1,6,6,-1,6,1,1,1,1]
private theorem k249_12 : ClosedSkeleton12 w249_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket249 : List (List Int) := [w249_0,w249_1,w249_2,w249_3,w249_4,w249_5,w249_6,w249_7,w249_8,w249_9,w249_10,w249_11,w249_12]
private theorem cov249 : dfaShardWords suffix249 6 = bucket249 := by decide +kernel
theorem close249 (v : List Int) (hv : v ∈ dfaShardWords suffix249 6) : ClosedSkeleton12 v := by
  rw [cov249] at hv
  simp only [bucket249,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k249_0
  · exact hv.symm ▸ k249_1
  · exact hv.symm ▸ k249_2
  · exact hv.symm ▸ k249_3
  · exact hv.symm ▸ k249_4
  · exact hv.symm ▸ k249_5
  · exact hv.symm ▸ k249_6
  · exact hv.symm ▸ k249_7
  · exact hv.symm ▸ k249_8
  · exact hv.symm ▸ k249_9
  · exact hv.symm ▸ k249_10
  · exact hv.symm ▸ k249_11
  · exact hv.symm ▸ k249_12
#print axioms close249
end AK3.Cost13.Batch
