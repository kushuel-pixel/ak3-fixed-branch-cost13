import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix760 : List Int := [1,-6,-1,-6,-1,6]
private def w760_0 : List Int := [-6,-1,-1,-6,-1,-6,1,-6,-1,-6,-1,6]
private theorem k760_0 : ClosedSkeleton12 w760_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_1 : List Int := [6,-1,-1,-6,1,-6,1,-6,-1,-6,-1,6]
private theorem k760_1 : ClosedSkeleton12 w760_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_2 : List Int := [-6,-1,-6,-1,-6,-6,1,-6,-1,-6,-1,6]
private theorem k760_2 : ClosedSkeleton12 w760_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_3 : List Int := [-1,6,1,1,-6,-6,1,-6,-1,-6,-1,6]
private theorem k760_3 : ClosedSkeleton12 w760_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w760_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_3 28 (by decide +kernel))
private def w760_4 : List Int := [-6,1,1,-6,-1,6,1,-6,-1,-6,-1,6]
private theorem k760_4 : ClosedSkeleton12 w760_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w760_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_4 28 (by decide +kernel))
private def w760_5 : List Int := [1,1,-6,-6,-1,6,1,-6,-1,-6,-1,6]
private theorem k760_5 : ClosedSkeleton12 w760_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_6 : List Int := [-1,-6,-6,1,1,6,1,-6,-1,-6,-1,6]
private theorem k760_6 : ClosedSkeleton12 w760_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_7 : List Int := [-6,1,-6,-1,6,6,1,-6,-1,-6,-1,6]
private theorem k760_7 : ClosedSkeleton12 w760_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w760_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_7 28 (by decide +kernel))
private def w760_8 : List Int := [6,1,-6,1,6,6,1,-6,-1,-6,-1,6]
private theorem k760_8 : ClosedSkeleton12 w760_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket760 : List (List Int) := [w760_0,w760_1,w760_2,w760_3,w760_4,w760_5,w760_6,w760_7,w760_8]
private theorem cov760 : dfaShardWords suffix760 6 = bucket760 := by decide +kernel
theorem close760 (v : List Int) (hv : v ∈ dfaShardWords suffix760 6) : ClosedSkeleton12 v := by
  rw [cov760] at hv
  simp only [bucket760,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k760_0
  · exact hv.symm ▸ k760_1
  · exact hv.symm ▸ k760_2
  · exact hv.symm ▸ k760_3
  · exact hv.symm ▸ k760_4
  · exact hv.symm ▸ k760_5
  · exact hv.symm ▸ k760_6
  · exact hv.symm ▸ k760_7
  · exact hv.symm ▸ k760_8
#print axioms close760
end AK3.Cost13.Batch
