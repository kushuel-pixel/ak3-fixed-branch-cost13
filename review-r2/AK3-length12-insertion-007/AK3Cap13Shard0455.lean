import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix455 : List Int := [6,1,6,1,6,1]
private def w455_0 : List Int := [-1,6,-1,-1,-1,-1,6,1,6,1,6,1]
private theorem k455_0 : ClosedSkeleton12 w455_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_1 : List Int := [-6,-6,-6,-1,6,-1,6,1,6,1,6,1]
private theorem k455_1 : ClosedSkeleton12 w455_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_2 : List Int := [6,6,6,-1,6,-1,6,1,6,1,6,1]
private theorem k455_2 : ClosedSkeleton12 w455_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w455_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_2 28 (by decide +kernel))
private def w455_3 : List Int := [6,6,-1,-6,1,1,6,1,6,1,6,1]
private theorem k455_3 : ClosedSkeleton12 w455_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_3 28 (by decide +kernel))
private def w455_4 : List Int := [1,1,6,1,-6,1,6,1,6,1,6,1]
private theorem k455_4 : ClosedSkeleton12 w455_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_5 : List Int := [-1,6,1,-6,-6,1,6,1,6,1,6,1]
private theorem k455_5 : ClosedSkeleton12 w455_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_6 : List Int := [1,1,6,1,6,1,6,1,6,1,6,1]
private theorem k455_6 : ClosedSkeleton12 w455_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w455_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_6 28 (by decide +kernel))
private def w455_7 : List Int := [-1,6,1,6,6,1,6,1,6,1,6,1]
private theorem k455_7 : ClosedSkeleton12 w455_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_8 : List Int := [-6,-1,-1,-6,-1,6,6,1,6,1,6,1]
private theorem k455_8 : ClosedSkeleton12 w455_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_9 : List Int := [6,-1,-1,-6,1,6,6,1,6,1,6,1]
private theorem k455_9 : ClosedSkeleton12 w455_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w455_10 : List Int := [1,6,1,1,6,6,6,1,6,1,6,1]
private theorem k455_10 : ClosedSkeleton12 w455_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w455_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w455_10 28 (by decide +kernel))
private def w455_11 : List Int := [6,1,6,1,6,6,6,1,6,1,6,1]
private theorem k455_11 : ClosedSkeleton12 w455_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket455 : List (List Int) := [w455_0,w455_1,w455_2,w455_3,w455_4,w455_5,w455_6,w455_7,w455_8,w455_9,w455_10,w455_11]
private theorem cov455 : dfaShardWords suffix455 6 = bucket455 := by decide +kernel
theorem close455 (v : List Int) (hv : v ∈ dfaShardWords suffix455 6) : ClosedSkeleton12 v := by
  rw [cov455] at hv
  simp only [bucket455,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k455_0
  · exact hv.symm ▸ k455_1
  · exact hv.symm ▸ k455_2
  · exact hv.symm ▸ k455_3
  · exact hv.symm ▸ k455_4
  · exact hv.symm ▸ k455_5
  · exact hv.symm ▸ k455_6
  · exact hv.symm ▸ k455_7
  · exact hv.symm ▸ k455_8
  · exact hv.symm ▸ k455_9
  · exact hv.symm ▸ k455_10
  · exact hv.symm ▸ k455_11
#print axioms close455
end AK3.Cost13.Batch
