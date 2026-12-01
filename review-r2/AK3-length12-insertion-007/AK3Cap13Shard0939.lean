import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix939 : List Int := [1,1,6,1,6,6]
private def w939_0 : List Int := [1,6,1,6,1,1,1,1,6,1,6,6]
private theorem k939_0 : ClosedSkeleton12 w939_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_1 : List Int := [6,1,6,6,1,1,1,1,6,1,6,6]
private theorem k939_1 : ClosedSkeleton12 w939_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_2 : List Int := [-1,-6,-6,-1,-6,1,1,1,6,1,6,6]
private theorem k939_2 : ClosedSkeleton12 w939_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w939_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_2 28 (by decide +kernel))
private def w939_3 : List Int := [1,-6,-6,-1,6,1,1,1,6,1,6,6]
private theorem k939_3 : ClosedSkeleton12 w939_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 28 (by decide +kernel))
private def w939_4 : List Int := [-1,-1,-1,-6,1,-6,1,1,6,1,6,6]
private theorem k939_4 : ClosedSkeleton12 w939_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_5 : List Int := [1,1,1,-6,1,-6,1,1,6,1,6,6]
private theorem k939_5 : ClosedSkeleton12 w939_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w939_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_5 28 (by decide +kernel))
private def w939_6 : List Int := [-6,1,-6,-6,-6,-6,1,1,6,1,6,6]
private theorem k939_6 : ClosedSkeleton12 w939_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_7 : List Int := [-6,1,6,-1,-1,6,1,1,6,1,6,6]
private theorem k939_7 : ClosedSkeleton12 w939_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_8 : List Int := [6,6,1,6,-1,6,1,1,6,1,6,6]
private theorem k939_8 : ClosedSkeleton12 w939_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_9 : List Int := [-6,1,6,1,1,6,1,1,6,1,6,6]
private theorem k939_9 : ClosedSkeleton12 w939_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_10 : List Int := [6,6,1,6,1,6,1,1,6,1,6,6]
private theorem k939_10 : ClosedSkeleton12 w939_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_11 : List Int := [1,1,-6,-1,6,6,1,1,6,1,6,6]
private theorem k939_11 : ClosedSkeleton12 w939_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w939_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_11 28 (by decide +kernel))
def bucket939 : List (List Int) := [w939_0,w939_1,w939_2,w939_3,w939_4,w939_5,w939_6,w939_7,w939_8,w939_9,w939_10,w939_11]
private theorem cov939 : dfaShardWords suffix939 6 = bucket939 := by decide +kernel
theorem close939 (v : List Int) (hv : v ∈ dfaShardWords suffix939 6) : ClosedSkeleton12 v := by
  rw [cov939] at hv
  simp only [bucket939,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k939_0
  · exact hv.symm ▸ k939_1
  · exact hv.symm ▸ k939_2
  · exact hv.symm ▸ k939_3
  · exact hv.symm ▸ k939_4
  · exact hv.symm ▸ k939_5
  · exact hv.symm ▸ k939_6
  · exact hv.symm ▸ k939_7
  · exact hv.symm ▸ k939_8
  · exact hv.symm ▸ k939_9
  · exact hv.symm ▸ k939_10
  · exact hv.symm ▸ k939_11
#print axioms close939
end AK3.Cost13.Batch
