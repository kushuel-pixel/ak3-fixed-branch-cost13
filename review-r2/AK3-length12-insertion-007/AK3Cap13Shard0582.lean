import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix582 : List Int := [-1,-6,-6,1,1,-6]
private def w582_0 : List Int := [6,6,-1,6,6,-1,-1,-6,-6,1,1,-6]
private theorem k582_0 : ClosedSkeleton12 w582_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w582_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_0 28 (by decide +kernel))
private def w582_1 : List Int := [-1,6,6,6,6,-1,-1,-6,-6,1,1,-6]
private theorem k582_1 : ClosedSkeleton12 w582_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-6,-6,1,1,-6]
private theorem k582_2 : ClosedSkeleton12 w582_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_3 : List Int := [1,-6,1,-6,-1,-6,-1,-6,-6,1,1,-6]
private theorem k582_3 : ClosedSkeleton12 w582_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_4 : List Int := [-1,-1,6,1,1,-6,-1,-6,-6,1,1,-6]
private theorem k582_4 : ClosedSkeleton12 w582_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_5 : List Int := [6,1,-6,-6,1,-6,-1,-6,-6,1,1,-6]
private theorem k582_5 : ClosedSkeleton12 w582_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_5 28 (by decide +kernel))
private def w582_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-6,-6,1,1,-6]
private theorem k582_6 : ClosedSkeleton12 w582_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_7 : List Int := [-6,1,6,6,-1,6,-1,-6,-6,1,1,-6]
private theorem k582_7 : ClosedSkeleton12 w582_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_8 : List Int := [1,6,1,6,1,6,-1,-6,-6,1,1,-6]
private theorem k582_8 : ClosedSkeleton12 w582_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_9 : List Int := [6,1,6,6,1,6,-1,-6,-6,1,1,-6]
private theorem k582_9 : ClosedSkeleton12 w582_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_10 : List Int := [1,-6,-6,-1,6,6,-1,-6,-6,1,1,-6]
private theorem k582_10 : ClosedSkeleton12 w582_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w582_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_10 28 (by decide +kernel))
def bucket582 : List (List Int) := [w582_0,w582_1,w582_2,w582_3,w582_4,w582_5,w582_6,w582_7,w582_8,w582_9,w582_10]
private theorem cov582 : dfaShardWords suffix582 6 = bucket582 := by decide +kernel
theorem close582 (v : List Int) (hv : v ∈ dfaShardWords suffix582 6) : ClosedSkeleton12 v := by
  rw [cov582] at hv
  simp only [bucket582,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k582_0
  · exact hv.symm ▸ k582_1
  · exact hv.symm ▸ k582_2
  · exact hv.symm ▸ k582_3
  · exact hv.symm ▸ k582_4
  · exact hv.symm ▸ k582_5
  · exact hv.symm ▸ k582_6
  · exact hv.symm ▸ k582_7
  · exact hv.symm ▸ k582_8
  · exact hv.symm ▸ k582_9
  · exact hv.symm ▸ k582_10
#print axioms close582
end AK3.Cost13.Batch
