import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix519 : List Int := [-1,6,-1,-6,-1,-6]
private def w519_0 : List Int := [-6,1,-6,-1,-1,-1,-1,6,-1,-6,-1,-6]
private theorem k519_0 : ClosedSkeleton12 w519_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_1 : List Int := [1,6,1,-6,-6,-1,-1,6,-1,-6,-1,-6]
private theorem k519_1 : ClosedSkeleton12 w519_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_2 : List Int := [-1,-1,6,1,6,-1,-1,6,-1,-6,-1,-6]
private theorem k519_2 : ClosedSkeleton12 w519_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_2 28 (by decide +kernel))
private def w519_3 : List Int := [1,1,6,6,-1,-6,-1,6,-1,-6,-1,-6]
private theorem k519_3 : ClosedSkeleton12 w519_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w519_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 28 (by decide +kernel))
private def w519_4 : List Int := [-1,6,6,1,1,-6,-1,6,-1,-6,-1,-6]
private theorem k519_4 : ClosedSkeleton12 w519_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_5 : List Int := [-6,-6,-6,-6,1,-6,-1,6,-1,-6,-1,-6]
private theorem k519_5 : ClosedSkeleton12 w519_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_6 : List Int := [-6,1,6,-1,-6,-6,-1,6,-1,-6,-1,-6]
private theorem k519_6 : ClosedSkeleton12 w519_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_7 : List Int := [-6,1,6,1,-6,-6,-1,6,-1,-6,-1,-6]
private theorem k519_7 : ClosedSkeleton12 w519_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_8 : List Int := [-6,-1,-1,6,-1,6,-1,6,-1,-6,-1,-6]
private theorem k519_8 : ClosedSkeleton12 w519_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w519_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_8 28 (by decide +kernel))
private def w519_9 : List Int := [-6,-1,-1,6,1,6,-1,6,-1,-6,-1,-6]
private theorem k519_9 : ClosedSkeleton12 w519_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w519_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_9 28 (by decide +kernel))
private def w519_10 : List Int := [-1,-6,1,1,6,6,-1,6,-1,-6,-1,-6]
private theorem k519_10 : ClosedSkeleton12 w519_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket519 : List (List Int) := [w519_0,w519_1,w519_2,w519_3,w519_4,w519_5,w519_6,w519_7,w519_8,w519_9,w519_10]
private theorem cov519 : dfaShardWords suffix519 6 = bucket519 := by decide +kernel
theorem close519 (v : List Int) (hv : v ∈ dfaShardWords suffix519 6) : ClosedSkeleton12 v := by
  rw [cov519] at hv
  simp only [bucket519,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k519_0
  · exact hv.symm ▸ k519_1
  · exact hv.symm ▸ k519_2
  · exact hv.symm ▸ k519_3
  · exact hv.symm ▸ k519_4
  · exact hv.symm ▸ k519_5
  · exact hv.symm ▸ k519_6
  · exact hv.symm ▸ k519_7
  · exact hv.symm ▸ k519_8
  · exact hv.symm ▸ k519_9
  · exact hv.symm ▸ k519_10
#print axioms close519
end AK3.Cost13.Batch
