import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix714 : List Int := [-1,-6,1,-6,-6,-6]
private def w714_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,1,-6,-6,-6]
private theorem k714_0 : ClosedSkeleton12 w714_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,1,-6,-6,-6]
private theorem k714_1 : ClosedSkeleton12 w714_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w714_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_1 28 (by decide +kernel))
private def w714_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,1,-6,-6,-6]
private theorem k714_2 : ClosedSkeleton12 w714_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 28 (by decide +kernel))
private def w714_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,1,-6,-6,-6]
private theorem k714_3 : ClosedSkeleton12 w714_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_4 : List Int := [6,6,1,-6,1,-6,-1,-6,1,-6,-6,-6]
private theorem k714_4 : ClosedSkeleton12 w714_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,1,-6,-6,-6]
private theorem k714_5 : ClosedSkeleton12 w714_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w714_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_5 28 (by decide +kernel))
private def w714_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,1,-6,-6,-6]
private theorem k714_6 : ClosedSkeleton12 w714_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,1,-6,-6,-6]
private theorem k714_7 : ClosedSkeleton12 w714_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_8 : List Int := [6,-1,-6,1,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_8 : ClosedSkeleton12 w714_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_8 28 (by decide +kernel))
private def w714_9 : List Int := [6,-1,6,1,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_9 : ClosedSkeleton12 w714_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_10 : ClosedSkeleton12 w714_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_11 : List Int := [1,1,1,6,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_11 : ClosedSkeleton12 w714_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_12 : List Int := [1,6,1,6,6,6,-1,-6,1,-6,-6,-6]
private theorem k714_12 : ClosedSkeleton12 w714_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 28 (by decide +kernel))
private def w714_13 : List Int := [6,1,6,6,6,6,-1,-6,1,-6,-6,-6]
private theorem k714_13 : ClosedSkeleton12 w714_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket714 : List (List Int) := [w714_0,w714_1,w714_2,w714_3,w714_4,w714_5,w714_6,w714_7,w714_8,w714_9,w714_10,w714_11,w714_12,w714_13]
private theorem cov714 : dfaShardWords suffix714 6 = bucket714 := by decide +kernel
theorem close714 (v : List Int) (hv : v ∈ dfaShardWords suffix714 6) : ClosedSkeleton12 v := by
  rw [cov714] at hv
  simp only [bucket714,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k714_0
  · exact hv.symm ▸ k714_1
  · exact hv.symm ▸ k714_2
  · exact hv.symm ▸ k714_3
  · exact hv.symm ▸ k714_4
  · exact hv.symm ▸ k714_5
  · exact hv.symm ▸ k714_6
  · exact hv.symm ▸ k714_7
  · exact hv.symm ▸ k714_8
  · exact hv.symm ▸ k714_9
  · exact hv.symm ▸ k714_10
  · exact hv.symm ▸ k714_11
  · exact hv.symm ▸ k714_12
  · exact hv.symm ▸ k714_13
#print axioms close714
end AK3.Cost13.Batch
