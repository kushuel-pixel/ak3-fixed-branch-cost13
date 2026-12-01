import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix927 : List Int := [-1,-1,-6,1,6,6]
private def w927_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-1,-6,1,6,6]
private theorem k927_0 : ClosedSkeleton12 w927_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_1 : List Int := [1,-6,1,-6,-1,-1,-1,-1,-6,1,6,6]
private theorem k927_1 : ClosedSkeleton12 w927_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_1 28 (by decide +kernel))
private def w927_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-1,-6,1,6,6]
private theorem k927_2 : ClosedSkeleton12 w927_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-1,-6,1,6,6]
private theorem k927_3 : ClosedSkeleton12 w927_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_4 : List Int := [6,6,1,-6,1,-6,-1,-1,-6,1,6,6]
private theorem k927_4 : ClosedSkeleton12 w927_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_5 : List Int := [1,6,1,-6,-6,-6,-1,-1,-6,1,6,6]
private theorem k927_5 : ClosedSkeleton12 w927_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-1,-6,1,6,6]
private theorem k927_6 : ClosedSkeleton12 w927_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_7 : List Int := [-6,-6,-1,6,-1,6,-1,-1,-6,1,6,6]
private theorem k927_7 : ClosedSkeleton12 w927_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_8 : List Int := [6,-1,-6,1,1,6,-1,-1,-6,1,6,6]
private theorem k927_8 : ClosedSkeleton12 w927_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w927_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_8 28 (by decide +kernel))
private def w927_9 : List Int := [6,-1,6,1,1,6,-1,-1,-6,1,6,6]
private theorem k927_9 : ClosedSkeleton12 w927_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_9 28 (by decide +kernel))
private def w927_10 : List Int := [-1,-1,-1,6,1,6,-1,-1,-6,1,6,6]
private theorem k927_10 : ClosedSkeleton12 w927_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_11 : List Int := [1,1,1,6,1,6,-1,-1,-6,1,6,6]
private theorem k927_11 : ClosedSkeleton12 w927_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_12 : List Int := [1,6,1,6,6,6,-1,-1,-6,1,6,6]
private theorem k927_12 : ClosedSkeleton12 w927_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_13 : List Int := [6,1,6,6,6,6,-1,-1,-6,1,6,6]
private theorem k927_13 : ClosedSkeleton12 w927_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w927_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 28 (by decide +kernel))
def bucket927 : List (List Int) := [w927_0,w927_1,w927_2,w927_3,w927_4,w927_5,w927_6,w927_7,w927_8,w927_9,w927_10,w927_11,w927_12,w927_13]
private theorem cov927 : dfaShardWords suffix927 6 = bucket927 := by decide +kernel
theorem close927 (v : List Int) (hv : v ∈ dfaShardWords suffix927 6) : ClosedSkeleton12 v := by
  rw [cov927] at hv
  simp only [bucket927,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k927_0
  · exact hv.symm ▸ k927_1
  · exact hv.symm ▸ k927_2
  · exact hv.symm ▸ k927_3
  · exact hv.symm ▸ k927_4
  · exact hv.symm ▸ k927_5
  · exact hv.symm ▸ k927_6
  · exact hv.symm ▸ k927_7
  · exact hv.symm ▸ k927_8
  · exact hv.symm ▸ k927_9
  · exact hv.symm ▸ k927_10
  · exact hv.symm ▸ k927_11
  · exact hv.symm ▸ k927_12
  · exact hv.symm ▸ k927_13
#print axioms close927
end AK3.Cost13.Batch
