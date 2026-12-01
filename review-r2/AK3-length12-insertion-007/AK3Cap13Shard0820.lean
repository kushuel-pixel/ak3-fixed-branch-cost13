import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix820 : List Int := [-6,-1,-6,1,1,6]
private def w820_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-1,-6,1,1,6]
private theorem k820_0 : ClosedSkeleton12 w820_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_0 28 (by decide +kernel))
private def w820_1 : List Int := [-1,6,-1,6,-1,-1,-6,-1,-6,1,1,6]
private theorem k820_1 : ClosedSkeleton12 w820_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_1 28 (by decide +kernel))
private def w820_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-1,-6,1,1,6]
private theorem k820_2 : ClosedSkeleton12 w820_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-1,-6,1,1,6]
private theorem k820_3 : ClosedSkeleton12 w820_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_4 : List Int := [-1,-1,6,1,1,1,-6,-1,-6,1,1,6]
private theorem k820_4 : ClosedSkeleton12 w820_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_4 28 (by decide +kernel))
private def w820_5 : List Int := [6,1,-6,-6,1,1,-6,-1,-6,1,1,6]
private theorem k820_5 : ClosedSkeleton12 w820_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_6 : List Int := [-1,-6,-6,-1,6,1,-6,-1,-6,1,1,6]
private theorem k820_6 : ClosedSkeleton12 w820_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-1,-6,1,1,6]
private theorem k820_7 : ClosedSkeleton12 w820_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_8 : List Int := [1,-6,1,1,1,-6,-6,-1,-6,1,1,6]
private theorem k820_8 : ClosedSkeleton12 w820_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-1,-6,1,1,6]
private theorem k820_9 : ClosedSkeleton12 w820_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_10 : List Int := [6,6,6,1,-6,-6,-6,-1,-6,1,1,6]
private theorem k820_10 : ClosedSkeleton12 w820_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket820 : List (List Int) := [w820_0,w820_1,w820_2,w820_3,w820_4,w820_5,w820_6,w820_7,w820_8,w820_9,w820_10]
private theorem cov820 : dfaShardWords suffix820 6 = bucket820 := by decide +kernel
theorem close820 (v : List Int) (hv : v ∈ dfaShardWords suffix820 6) : ClosedSkeleton12 v := by
  rw [cov820] at hv
  simp only [bucket820,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k820_0
  · exact hv.symm ▸ k820_1
  · exact hv.symm ▸ k820_2
  · exact hv.symm ▸ k820_3
  · exact hv.symm ▸ k820_4
  · exact hv.symm ▸ k820_5
  · exact hv.symm ▸ k820_6
  · exact hv.symm ▸ k820_7
  · exact hv.symm ▸ k820_8
  · exact hv.symm ▸ k820_9
  · exact hv.symm ▸ k820_10
#print axioms close820
end AK3.Cost13.Batch
