import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix798 : List Int := [-1,6,1,6,-1,6]
private def w798_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,6,1,6,-1,6]
private theorem k798_0 : ClosedSkeleton12 w798_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_1 : List Int := [-6,-6,-1,6,-1,-1,-1,6,1,6,-1,6]
private theorem k798_1 : ClosedSkeleton12 w798_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_1 28 (by decide +kernel))
private def w798_2 : List Int := [-1,-1,6,1,-6,-1,-1,6,1,6,-1,6]
private theorem k798_2 : ClosedSkeleton12 w798_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_3 : List Int := [6,1,-6,-6,-6,-1,-1,6,1,6,-1,6]
private theorem k798_3 : ClosedSkeleton12 w798_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_4 : List Int := [1,6,1,6,6,-1,-1,6,1,6,-1,6]
private theorem k798_4 : ClosedSkeleton12 w798_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_5 : List Int := [6,1,6,6,6,-1,-1,6,1,6,-1,6]
private theorem k798_5 : ClosedSkeleton12 w798_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w798_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_5 28 (by decide +kernel))
private def w798_6 : List Int := [6,6,-1,-1,-1,-6,-1,6,1,6,-1,6]
private theorem k798_6 : ClosedSkeleton12 w798_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_6 28 (by decide +kernel))
private def w798_7 : List Int := [-1,6,6,-1,-1,-6,-1,6,1,6,-1,6]
private theorem k798_7 : ClosedSkeleton12 w798_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_8 : List Int := [6,6,1,1,1,-6,-1,6,1,6,-1,6]
private theorem k798_8 : ClosedSkeleton12 w798_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w798_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_8 28 (by decide +kernel))
private def w798_9 : List Int := [1,1,6,6,1,-6,-1,6,1,6,-1,6]
private theorem k798_9 : ClosedSkeleton12 w798_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_10 : List Int := [-6,-1,6,1,-6,-6,-1,6,1,6,-1,6]
private theorem k798_10 : ClosedSkeleton12 w798_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w798_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 28 (by decide +kernel))
private def w798_11 : List Int := [-6,1,1,6,1,6,-1,6,1,6,-1,6]
private theorem k798_11 : ClosedSkeleton12 w798_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 28 (by decide +kernel))
private def w798_12 : List Int := [-1,-6,-1,-1,6,6,-1,6,1,6,-1,6]
private theorem k798_12 : ClosedSkeleton12 w798_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket798 : List (List Int) := [w798_0,w798_1,w798_2,w798_3,w798_4,w798_5,w798_6,w798_7,w798_8,w798_9,w798_10,w798_11,w798_12]
private theorem cov798 : dfaShardWords suffix798 6 = bucket798 := by decide +kernel
theorem close798 (v : List Int) (hv : v ∈ dfaShardWords suffix798 6) : ClosedSkeleton12 v := by
  rw [cov798] at hv
  simp only [bucket798,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k798_0
  · exact hv.symm ▸ k798_1
  · exact hv.symm ▸ k798_2
  · exact hv.symm ▸ k798_3
  · exact hv.symm ▸ k798_4
  · exact hv.symm ▸ k798_5
  · exact hv.symm ▸ k798_6
  · exact hv.symm ▸ k798_7
  · exact hv.symm ▸ k798_8
  · exact hv.symm ▸ k798_9
  · exact hv.symm ▸ k798_10
  · exact hv.symm ▸ k798_11
  · exact hv.symm ▸ k798_12
#print axioms close798
end AK3.Cost13.Batch
