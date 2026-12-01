import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix461 : List Int := [6,-1,-1,6,6,1]
private def w461_0 : List Int := [-1,6,1,-6,-1,-1,6,-1,-1,6,6,1]
private theorem k461_0 : ClosedSkeleton12 w461_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_0 28 (by decide +kernel))
private def w461_1 : List Int := [-1,6,1,6,-1,-1,6,-1,-1,6,6,1]
private theorem k461_1 : ClosedSkeleton12 w461_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_2 : List Int := [6,6,1,1,-6,-1,6,-1,-1,6,6,1]
private theorem k461_2 : ClosedSkeleton12 w461_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w461_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 28 (by decide +kernel))
private def w461_3 : List Int := [-1,-1,-1,-1,6,-1,6,-1,-1,6,6,1]
private theorem k461_3 : ClosedSkeleton12 w461_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_4 : List Int := [-6,1,1,6,6,-1,6,-1,-1,6,6,1]
private theorem k461_4 : ClosedSkeleton12 w461_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_4 28 (by decide +kernel))
private def w461_5 : List Int := [-6,-1,6,6,1,1,6,-1,-1,6,6,1]
private theorem k461_5 : ClosedSkeleton12 w461_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_6 : List Int := [-1,-6,-6,1,-6,1,6,-1,-1,6,6,1]
private theorem k461_6 : ClosedSkeleton12 w461_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_7 : List Int := [-1,-6,-6,1,6,1,6,-1,-1,6,6,1]
private theorem k461_7 : ClosedSkeleton12 w461_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_7 28 (by decide +kernel))
private def w461_8 : List Int := [6,1,-6,-1,-1,6,6,-1,-1,6,6,1]
private theorem k461_8 : ClosedSkeleton12 w461_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_9 : List Int := [6,6,1,-6,-1,6,6,-1,-1,6,6,1]
private theorem k461_9 : ClosedSkeleton12 w461_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_10 : List Int := [-6,1,-6,1,1,6,6,-1,-1,6,6,1]
private theorem k461_10 : ClosedSkeleton12 w461_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_11 : List Int := [-6,-6,1,-6,1,6,6,-1,-1,6,6,1]
private theorem k461_11 : ClosedSkeleton12 w461_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w461_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 28 (by decide +kernel))
private def w461_12 : List Int := [-1,-1,6,-1,6,6,6,-1,-1,6,6,1]
private theorem k461_12 : ClosedSkeleton12 w461_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_13 : List Int := [-1,6,-1,6,6,6,6,-1,-1,6,6,1]
private theorem k461_13 : ClosedSkeleton12 w461_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket461 : List (List Int) := [w461_0,w461_1,w461_2,w461_3,w461_4,w461_5,w461_6,w461_7,w461_8,w461_9,w461_10,w461_11,w461_12,w461_13]
private theorem cov461 : dfaShardWords suffix461 6 = bucket461 := by decide +kernel
theorem close461 (v : List Int) (hv : v ∈ dfaShardWords suffix461 6) : ClosedSkeleton12 v := by
  rw [cov461] at hv
  simp only [bucket461,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k461_0
  · exact hv.symm ▸ k461_1
  · exact hv.symm ▸ k461_2
  · exact hv.symm ▸ k461_3
  · exact hv.symm ▸ k461_4
  · exact hv.symm ▸ k461_5
  · exact hv.symm ▸ k461_6
  · exact hv.symm ▸ k461_7
  · exact hv.symm ▸ k461_8
  · exact hv.symm ▸ k461_9
  · exact hv.symm ▸ k461_10
  · exact hv.symm ▸ k461_11
  · exact hv.symm ▸ k461_12
  · exact hv.symm ▸ k461_13
#print axioms close461
end AK3.Cost13.Batch
