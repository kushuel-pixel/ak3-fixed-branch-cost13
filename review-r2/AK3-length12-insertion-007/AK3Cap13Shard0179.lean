import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix179 : List Int := [-6,-6,-6,-1,6,-1]
private def w179_0 : List Int := [-6,-6,-6,-6,-1,-1,-6,-6,-6,-1,6,-1]
private theorem k179_0 : ClosedSkeleton12 w179_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w179_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_0 28 (by decide +kernel))
private def w179_1 : List Int := [-1,-6,-6,-6,-6,-1,-6,-6,-6,-1,6,-1]
private theorem k179_1 : ClosedSkeleton12 w179_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_2 : List Int := [6,6,1,1,1,1,-6,-6,-6,-1,6,-1]
private theorem k179_2 : ClosedSkeleton12 w179_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_3 : List Int := [1,1,6,6,1,1,-6,-6,-6,-1,6,-1]
private theorem k179_3 : ClosedSkeleton12 w179_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_4 : List Int := [-6,-1,6,1,-6,1,-6,-6,-6,-1,6,-1]
private theorem k179_4 : ClosedSkeleton12 w179_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_5 : List Int := [6,-1,-6,1,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_5 : ClosedSkeleton12 w179_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_6 : List Int := [6,-1,6,1,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_6 : ClosedSkeleton12 w179_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 28 (by decide +kernel))
private def w179_7 : List Int := [-1,-1,-1,6,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_7 : ClosedSkeleton12 w179_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_7 28 (by decide +kernel))
private def w179_8 : List Int := [1,1,1,6,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_8 : ClosedSkeleton12 w179_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_9 : List Int := [-6,1,-6,-6,-1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_9 : ClosedSkeleton12 w179_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w179_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 28 (by decide +kernel))
private def w179_10 : List Int := [-1,-6,-1,6,-1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_10 : ClosedSkeleton12 w179_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_11 : List Int := [-6,1,-6,-6,1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_11 : ClosedSkeleton12 w179_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w179_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_11 28 (by decide +kernel))
private def w179_12 : List Int := [-1,-6,-1,6,1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_12 : ClosedSkeleton12 w179_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_13 : List Int := [-6,-1,-1,-6,-6,-6,-6,-6,-6,-1,6,-1]
private theorem k179_13 : ClosedSkeleton12 w179_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket179 : List (List Int) := [w179_0,w179_1,w179_2,w179_3,w179_4,w179_5,w179_6,w179_7,w179_8,w179_9,w179_10,w179_11,w179_12,w179_13]
private theorem cov179 : dfaShardWords suffix179 6 = bucket179 := by decide +kernel
theorem close179 (v : List Int) (hv : v ∈ dfaShardWords suffix179 6) : ClosedSkeleton12 v := by
  rw [cov179] at hv
  simp only [bucket179,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k179_0
  · exact hv.symm ▸ k179_1
  · exact hv.symm ▸ k179_2
  · exact hv.symm ▸ k179_3
  · exact hv.symm ▸ k179_4
  · exact hv.symm ▸ k179_5
  · exact hv.symm ▸ k179_6
  · exact hv.symm ▸ k179_7
  · exact hv.symm ▸ k179_8
  · exact hv.symm ▸ k179_9
  · exact hv.symm ▸ k179_10
  · exact hv.symm ▸ k179_11
  · exact hv.symm ▸ k179_12
  · exact hv.symm ▸ k179_13
#print axioms close179
end AK3.Cost13.Batch
