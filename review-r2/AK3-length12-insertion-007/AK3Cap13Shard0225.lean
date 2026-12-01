import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix225 : List Int := [1,1,1,6,6,-1]
private def w225_0 : List Int := [6,-1,-6,-6,-6,1,1,1,1,6,6,-1]
private theorem k225_0 : ClosedSkeleton12 w225_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w225_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_0 28 (by decide +kernel))
private def w225_1 : List Int := [6,-1,6,6,6,1,1,1,1,6,6,-1]
private theorem k225_1 : ClosedSkeleton12 w225_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_2 : List Int := [6,6,-1,-1,-1,-6,1,1,1,6,6,-1]
private theorem k225_2 : ClosedSkeleton12 w225_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_3 : List Int := [-1,6,6,-1,-1,-6,1,1,1,6,6,-1]
private theorem k225_3 : ClosedSkeleton12 w225_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w225_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_3 28 (by decide +kernel))
private def w225_4 : List Int := [6,6,1,1,1,-6,1,1,1,6,6,-1]
private theorem k225_4 : ClosedSkeleton12 w225_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_5 : List Int := [1,1,6,6,1,-6,1,1,1,6,6,-1]
private theorem k225_5 : ClosedSkeleton12 w225_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_6 : List Int := [-6,-1,6,1,-6,-6,1,1,1,6,6,-1]
private theorem k225_6 : ClosedSkeleton12 w225_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w225_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_6 28 (by decide +kernel))
private def w225_7 : List Int := [-6,1,1,6,1,6,1,1,1,6,6,-1]
private theorem k225_7 : ClosedSkeleton12 w225_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_8 : List Int := [-1,-6,-1,-1,6,6,1,1,1,6,6,-1]
private theorem k225_8 : ClosedSkeleton12 w225_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket225 : List (List Int) := [w225_0,w225_1,w225_2,w225_3,w225_4,w225_5,w225_6,w225_7,w225_8]
private theorem cov225 : dfaShardWords suffix225 6 = bucket225 := by decide +kernel
theorem close225 (v : List Int) (hv : v ∈ dfaShardWords suffix225 6) : ClosedSkeleton12 v := by
  rw [cov225] at hv
  simp only [bucket225,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k225_0
  · exact hv.symm ▸ k225_1
  · exact hv.symm ▸ k225_2
  · exact hv.symm ▸ k225_3
  · exact hv.symm ▸ k225_4
  · exact hv.symm ▸ k225_5
  · exact hv.symm ▸ k225_6
  · exact hv.symm ▸ k225_7
  · exact hv.symm ▸ k225_8
#print axioms close225
end AK3.Cost13.Batch
