import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix933 : List Int := [-1,-6,-6,1,6,6]
private def w933_0 : List Int := [-6,1,-6,-1,-1,-1,-1,-6,-6,1,6,6]
private theorem k933_0 : ClosedSkeleton12 w933_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_1 : List Int := [1,6,1,-6,-6,-1,-1,-6,-6,1,6,6]
private theorem k933_1 : ClosedSkeleton12 w933_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_2 : List Int := [-1,-1,6,1,6,-1,-1,-6,-6,1,6,6]
private theorem k933_2 : ClosedSkeleton12 w933_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_3 : List Int := [1,1,6,6,-1,-6,-1,-6,-6,1,6,6]
private theorem k933_3 : ClosedSkeleton12 w933_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_4 : List Int := [-1,6,6,1,1,-6,-1,-6,-6,1,6,6]
private theorem k933_4 : ClosedSkeleton12 w933_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_4 28 (by decide +kernel))
private def w933_5 : List Int := [-6,-6,-6,-6,1,-6,-1,-6,-6,1,6,6]
private theorem k933_5 : ClosedSkeleton12 w933_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_6 : List Int := [-6,1,6,-1,-6,-6,-1,-6,-6,1,6,6]
private theorem k933_6 : ClosedSkeleton12 w933_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_6 28 (by decide +kernel))
private def w933_7 : List Int := [-6,1,6,1,-6,-6,-1,-6,-6,1,6,6]
private theorem k933_7 : ClosedSkeleton12 w933_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_7 28 (by decide +kernel))
private def w933_8 : List Int := [-6,-1,-1,6,-1,6,-1,-6,-6,1,6,6]
private theorem k933_8 : ClosedSkeleton12 w933_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_8 28 (by decide +kernel))
private def w933_9 : List Int := [-6,-1,-1,6,1,6,-1,-6,-6,1,6,6]
private theorem k933_9 : ClosedSkeleton12 w933_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_10 : List Int := [-1,-6,1,1,6,6,-1,-6,-6,1,6,6]
private theorem k933_10 : ClosedSkeleton12 w933_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket933 : List (List Int) := [w933_0,w933_1,w933_2,w933_3,w933_4,w933_5,w933_6,w933_7,w933_8,w933_9,w933_10]
private theorem cov933 : dfaShardWords suffix933 6 = bucket933 := by decide +kernel
theorem close933 (v : List Int) (hv : v ∈ dfaShardWords suffix933 6) : ClosedSkeleton12 v := by
  rw [cov933] at hv
  simp only [bucket933,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k933_0
  · exact hv.symm ▸ k933_1
  · exact hv.symm ▸ k933_2
  · exact hv.symm ▸ k933_3
  · exact hv.symm ▸ k933_4
  · exact hv.symm ▸ k933_5
  · exact hv.symm ▸ k933_6
  · exact hv.symm ▸ k933_7
  · exact hv.symm ▸ k933_8
  · exact hv.symm ▸ k933_9
  · exact hv.symm ▸ k933_10
#print axioms close933
end AK3.Cost13.Batch
