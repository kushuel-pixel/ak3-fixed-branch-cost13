import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix503 : List Int := [-6,-6,-6,-1,-1,-6]
private def w503_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-6,-6,-1,-1,-6]
private theorem k503_0 : ClosedSkeleton12 w503_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_0 28 (by decide +kernel))
private def w503_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-6,-6,-1,-1,-6]
private theorem k503_1 : ClosedSkeleton12 w503_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_1 28 (by decide +kernel))
private def w503_2 : List Int := [6,6,6,-1,6,-1,-6,-6,-6,-1,-1,-6]
private theorem k503_2 : ClosedSkeleton12 w503_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_3 : List Int := [6,6,-1,-6,1,1,-6,-6,-6,-1,-1,-6]
private theorem k503_3 : ClosedSkeleton12 w503_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w503_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_3 28 (by decide +kernel))
private def w503_4 : List Int := [1,1,6,1,-6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_4 : ClosedSkeleton12 w503_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w503_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_4 28 (by decide +kernel))
private def w503_5 : List Int := [-1,6,1,-6,-6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_5 : ClosedSkeleton12 w503_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_6 : List Int := [1,1,6,1,6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_6 : ClosedSkeleton12 w503_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_7 : List Int := [-1,6,1,6,6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_7 : ClosedSkeleton12 w503_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_8 : ClosedSkeleton12 w503_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_9 : List Int := [1,-6,-6,1,1,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_9 : ClosedSkeleton12 w503_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_10 : List Int := [6,-1,-1,6,1,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_10 : ClosedSkeleton12 w503_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_11 : ClosedSkeleton12 w503_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w503_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 28 (by decide +kernel))
private def w503_12 : List Int := [6,1,-6,1,-6,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_12 : ClosedSkeleton12 w503_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket503 : List (List Int) := [w503_0,w503_1,w503_2,w503_3,w503_4,w503_5,w503_6,w503_7,w503_8,w503_9,w503_10,w503_11,w503_12]
private theorem cov503 : dfaShardWords suffix503 6 = bucket503 := by decide +kernel
theorem close503 (v : List Int) (hv : v ∈ dfaShardWords suffix503 6) : ClosedSkeleton12 v := by
  rw [cov503] at hv
  simp only [bucket503,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k503_0
  · exact hv.symm ▸ k503_1
  · exact hv.symm ▸ k503_2
  · exact hv.symm ▸ k503_3
  · exact hv.symm ▸ k503_4
  · exact hv.symm ▸ k503_5
  · exact hv.symm ▸ k503_6
  · exact hv.symm ▸ k503_7
  · exact hv.symm ▸ k503_8
  · exact hv.symm ▸ k503_9
  · exact hv.symm ▸ k503_10
  · exact hv.symm ▸ k503_11
  · exact hv.symm ▸ k503_12
#print axioms close503
end AK3.Cost13.Batch
