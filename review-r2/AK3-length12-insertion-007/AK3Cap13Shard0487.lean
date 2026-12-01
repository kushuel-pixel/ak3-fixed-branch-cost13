import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix487 : List Int := [-6,-1,-1,-1,-1,-6]
private def w487_0 : List Int := [6,6,-1,-6,-1,-1,-6,-1,-1,-1,-1,-6]
private theorem k487_0 : ClosedSkeleton12 w487_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_0 28 (by decide +kernel))
private def w487_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-1,-1,-1,-1,-6]
private theorem k487_1 : ClosedSkeleton12 w487_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_2 : List Int := [1,6,-1,6,6,-1,-6,-1,-1,-1,-1,-6]
private theorem k487_2 : ClosedSkeleton12 w487_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_3 : List Int := [-1,6,1,1,1,1,-6,-1,-1,-1,-1,-6]
private theorem k487_3 : ClosedSkeleton12 w487_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_4 : List Int := [-6,-6,-6,-1,6,1,-6,-1,-1,-1,-1,-6]
private theorem k487_4 : ClosedSkeleton12 w487_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_5 : List Int := [6,6,6,-1,6,1,-6,-1,-1,-1,-1,-6]
private theorem k487_5 : ClosedSkeleton12 w487_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w487_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_5 28 (by decide +kernel))
private def w487_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_6 : ClosedSkeleton12 w487_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_7 : List Int := [-6,1,1,-6,1,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_7 : ClosedSkeleton12 w487_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_8 : List Int := [1,1,-6,-6,1,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_8 : ClosedSkeleton12 w487_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_9 : ClosedSkeleton12 w487_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_9 28 (by decide +kernel))
private def w487_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_10 : ClosedSkeleton12 w487_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket487 : List (List Int) := [w487_0,w487_1,w487_2,w487_3,w487_4,w487_5,w487_6,w487_7,w487_8,w487_9,w487_10]
private theorem cov487 : dfaShardWords suffix487 6 = bucket487 := by decide +kernel
theorem close487 (v : List Int) (hv : v ∈ dfaShardWords suffix487 6) : ClosedSkeleton12 v := by
  rw [cov487] at hv
  simp only [bucket487,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k487_0
  · exact hv.symm ▸ k487_1
  · exact hv.symm ▸ k487_2
  · exact hv.symm ▸ k487_3
  · exact hv.symm ▸ k487_4
  · exact hv.symm ▸ k487_5
  · exact hv.symm ▸ k487_6
  · exact hv.symm ▸ k487_7
  · exact hv.symm ▸ k487_8
  · exact hv.symm ▸ k487_9
  · exact hv.symm ▸ k487_10
#print axioms close487
end AK3.Cost13.Batch
