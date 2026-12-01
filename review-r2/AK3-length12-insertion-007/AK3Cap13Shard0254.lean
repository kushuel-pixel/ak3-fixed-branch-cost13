import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix254 : List Int := [6,-1,-6,1,1,1]
private def w254_0 : List Int := [-6,1,1,-6,-1,-1,6,-1,-6,1,1,1]
private theorem k254_0 : ClosedSkeleton12 w254_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_1 : List Int := [1,1,-6,-6,-1,-1,6,-1,-6,1,1,1]
private theorem k254_1 : ClosedSkeleton12 w254_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_2 : List Int := [1,6,1,1,-6,-1,6,-1,-6,1,1,1]
private theorem k254_2 : ClosedSkeleton12 w254_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_3 : List Int := [6,1,6,1,-6,-1,6,-1,-6,1,1,1]
private theorem k254_3 : ClosedSkeleton12 w254_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_4 : List Int := [-6,1,-6,-1,6,-1,6,-1,-6,1,1,1]
private theorem k254_4 : ClosedSkeleton12 w254_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_5 : List Int := [6,1,-6,1,6,-1,6,-1,-6,1,1,1]
private theorem k254_5 : ClosedSkeleton12 w254_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_6 : List Int := [6,6,-1,6,6,1,6,-1,-6,1,1,1]
private theorem k254_6 : ClosedSkeleton12 w254_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w254_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_6 28 (by decide +kernel))
private def w254_7 : List Int := [-1,6,6,6,6,1,6,-1,-6,1,1,1]
private theorem k254_7 : ClosedSkeleton12 w254_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_8 : List Int := [1,1,6,-1,-1,6,6,-1,-6,1,1,1]
private theorem k254_8 : ClosedSkeleton12 w254_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_9 : List Int := [1,6,-1,-6,-1,6,6,-1,-6,1,1,1]
private theorem k254_9 : ClosedSkeleton12 w254_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 28 (by decide +kernel))
private def w254_10 : List Int := [-6,-1,6,6,1,6,6,-1,-6,1,1,1]
private theorem k254_10 : ClosedSkeleton12 w254_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w254_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_10 28 (by decide +kernel))
private def w254_11 : List Int := [-1,-6,-6,1,6,6,6,-1,-6,1,1,1]
private theorem k254_11 : ClosedSkeleton12 w254_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket254 : List (List Int) := [w254_0,w254_1,w254_2,w254_3,w254_4,w254_5,w254_6,w254_7,w254_8,w254_9,w254_10,w254_11]
private theorem cov254 : dfaShardWords suffix254 6 = bucket254 := by decide +kernel
theorem close254 (v : List Int) (hv : v ∈ dfaShardWords suffix254 6) : ClosedSkeleton12 v := by
  rw [cov254] at hv
  simp only [bucket254,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k254_0
  · exact hv.symm ▸ k254_1
  · exact hv.symm ▸ k254_2
  · exact hv.symm ▸ k254_3
  · exact hv.symm ▸ k254_4
  · exact hv.symm ▸ k254_5
  · exact hv.symm ▸ k254_6
  · exact hv.symm ▸ k254_7
  · exact hv.symm ▸ k254_8
  · exact hv.symm ▸ k254_9
  · exact hv.symm ▸ k254_10
  · exact hv.symm ▸ k254_11
#print axioms close254
end AK3.Cost13.Batch
