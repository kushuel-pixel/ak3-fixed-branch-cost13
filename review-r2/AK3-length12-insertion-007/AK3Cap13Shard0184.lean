import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix184 : List Int := [-6,1,6,-1,6,-1]
private def w184_0 : List Int := [-1,6,-1,-1,-1,-1,-6,1,6,-1,6,-1]
private theorem k184_0 : ClosedSkeleton12 w184_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_1 : List Int := [-6,-6,-6,-1,6,-1,-6,1,6,-1,6,-1]
private theorem k184_1 : ClosedSkeleton12 w184_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_1 28 (by decide +kernel))
private def w184_2 : List Int := [6,6,6,-1,6,-1,-6,1,6,-1,6,-1]
private theorem k184_2 : ClosedSkeleton12 w184_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_2 28 (by decide +kernel))
private def w184_3 : List Int := [6,6,-1,-6,1,1,-6,1,6,-1,6,-1]
private theorem k184_3 : ClosedSkeleton12 w184_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_3 28 (by decide +kernel))
private def w184_4 : List Int := [1,1,6,1,-6,1,-6,1,6,-1,6,-1]
private theorem k184_4 : ClosedSkeleton12 w184_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 28 (by decide +kernel))
private def w184_5 : List Int := [-1,6,1,-6,-6,1,-6,1,6,-1,6,-1]
private theorem k184_5 : ClosedSkeleton12 w184_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_5 28 (by decide +kernel))
private def w184_6 : List Int := [1,1,6,1,6,1,-6,1,6,-1,6,-1]
private theorem k184_6 : ClosedSkeleton12 w184_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_7 : List Int := [-1,6,1,6,6,1,-6,1,6,-1,6,-1]
private theorem k184_7 : ClosedSkeleton12 w184_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,1,6,-1,6,-1]
private theorem k184_8 : ClosedSkeleton12 w184_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_9 : List Int := [1,-6,-6,1,1,-6,-6,1,6,-1,6,-1]
private theorem k184_9 : ClosedSkeleton12 w184_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_10 : List Int := [6,-1,-1,6,1,-6,-6,1,6,-1,6,-1]
private theorem k184_10 : ClosedSkeleton12 w184_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_11 : List Int := [-6,1,-6,-1,-6,-6,-6,1,6,-1,6,-1]
private theorem k184_11 : ClosedSkeleton12 w184_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_11 28 (by decide +kernel))
private def w184_12 : List Int := [6,1,-6,1,-6,-6,-6,1,6,-1,6,-1]
private theorem k184_12 : ClosedSkeleton12 w184_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 28 (by decide +kernel))
def bucket184 : List (List Int) := [w184_0,w184_1,w184_2,w184_3,w184_4,w184_5,w184_6,w184_7,w184_8,w184_9,w184_10,w184_11,w184_12]
private theorem cov184 : dfaShardWords suffix184 6 = bucket184 := by decide +kernel
theorem close184 (v : List Int) (hv : v ∈ dfaShardWords suffix184 6) : ClosedSkeleton12 v := by
  rw [cov184] at hv
  simp only [bucket184,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k184_0
  · exact hv.symm ▸ k184_1
  · exact hv.symm ▸ k184_2
  · exact hv.symm ▸ k184_3
  · exact hv.symm ▸ k184_4
  · exact hv.symm ▸ k184_5
  · exact hv.symm ▸ k184_6
  · exact hv.symm ▸ k184_7
  · exact hv.symm ▸ k184_8
  · exact hv.symm ▸ k184_9
  · exact hv.symm ▸ k184_10
  · exact hv.symm ▸ k184_11
  · exact hv.symm ▸ k184_12
#print axioms close184
end AK3.Cost13.Batch
