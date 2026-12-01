import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix593 : List Int := [6,6,6,1,1,-6]
private def w593_0 : List Int := [6,6,-1,-6,-1,-1,6,6,6,1,1,-6]
private theorem k593_0 : ClosedSkeleton12 w593_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_1 : List Int := [-1,-1,6,-1,-6,-1,6,6,6,1,1,-6]
private theorem k593_1 : ClosedSkeleton12 w593_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_2 : List Int := [1,6,-1,6,6,-1,6,6,6,1,1,-6]
private theorem k593_2 : ClosedSkeleton12 w593_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_3 : List Int := [-1,6,1,1,1,1,6,6,6,1,1,-6]
private theorem k593_3 : ClosedSkeleton12 w593_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w593_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_3 28 (by decide +kernel))
private def w593_4 : List Int := [-6,-6,-6,-1,6,1,6,6,6,1,1,-6]
private theorem k593_4 : ClosedSkeleton12 w593_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w593_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_4 28 (by decide +kernel))
private def w593_5 : List Int := [6,6,6,-1,6,1,6,6,6,1,1,-6]
private theorem k593_5 : ClosedSkeleton12 w593_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_5 28 (by decide +kernel))
private def w593_6 : List Int := [-1,-6,-6,-1,-1,6,6,6,6,1,1,-6]
private theorem k593_6 : ClosedSkeleton12 w593_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_7 : List Int := [-6,1,1,-6,1,6,6,6,6,1,1,-6]
private theorem k593_7 : ClosedSkeleton12 w593_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w593_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w593_7 28 (by decide +kernel))
private def w593_8 : List Int := [1,1,-6,-6,1,6,6,6,6,1,1,-6]
private theorem k593_8 : ClosedSkeleton12 w593_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_9 : List Int := [-1,6,-1,-1,6,6,6,6,6,1,1,-6]
private theorem k593_9 : ClosedSkeleton12 w593_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w593_10 : List Int := [-6,-1,-6,1,6,6,6,6,6,1,1,-6]
private theorem k593_10 : ClosedSkeleton12 w593_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket593 : List (List Int) := [w593_0,w593_1,w593_2,w593_3,w593_4,w593_5,w593_6,w593_7,w593_8,w593_9,w593_10]
private theorem cov593 : dfaShardWords suffix593 6 = bucket593 := by decide +kernel
theorem close593 (v : List Int) (hv : v ∈ dfaShardWords suffix593 6) : ClosedSkeleton12 v := by
  rw [cov593] at hv
  simp only [bucket593,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k593_0
  · exact hv.symm ▸ k593_1
  · exact hv.symm ▸ k593_2
  · exact hv.symm ▸ k593_3
  · exact hv.symm ▸ k593_4
  · exact hv.symm ▸ k593_5
  · exact hv.symm ▸ k593_6
  · exact hv.symm ▸ k593_7
  · exact hv.symm ▸ k593_8
  · exact hv.symm ▸ k593_9
  · exact hv.symm ▸ k593_10
#print axioms close593
end AK3.Cost13.Batch
