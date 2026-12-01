import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix413 : List Int := [6,6,-1,-1,6,1]
private def w413_0 : List Int := [-1,-6,1,6,-1,-1,6,6,-1,-1,6,1]
private theorem k413_0 : ClosedSkeleton12 w413_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_1 : List Int := [-6,1,1,-6,-6,-1,6,6,-1,-1,6,1]
private theorem k413_1 : ClosedSkeleton12 w413_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_2 : List Int := [1,1,-6,-6,-6,-1,6,6,-1,-1,6,1]
private theorem k413_2 : ClosedSkeleton12 w413_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_3 : List Int := [6,6,1,1,6,-1,6,6,-1,-1,6,1]
private theorem k413_3 : ClosedSkeleton12 w413_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_4 : List Int := [1,1,6,6,6,-1,6,6,-1,-1,6,1]
private theorem k413_4 : ClosedSkeleton12 w413_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 28 (by decide +kernel))
private def w413_5 : List Int := [-6,-1,-6,-6,1,1,6,6,-1,-1,6,1]
private theorem k413_5 : ClosedSkeleton12 w413_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_6 : List Int := [-1,6,6,1,6,1,6,6,-1,-1,6,1]
private theorem k413_6 : ClosedSkeleton12 w413_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_6 28 (by decide +kernel))
private def w413_7 : List Int := [1,-6,-1,-1,-1,6,6,6,-1,-1,6,1]
private theorem k413_7 : ClosedSkeleton12 w413_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_8 : List Int := [1,-6,1,1,1,6,6,6,-1,-1,6,1]
private theorem k413_8 : ClosedSkeleton12 w413_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_8 28 (by decide +kernel))
def bucket413 : List (List Int) := [w413_0,w413_1,w413_2,w413_3,w413_4,w413_5,w413_6,w413_7,w413_8]
private theorem cov413 : dfaShardWords suffix413 6 = bucket413 := by decide +kernel
theorem close413 (v : List Int) (hv : v ∈ dfaShardWords suffix413 6) : ClosedSkeleton12 v := by
  rw [cov413] at hv
  simp only [bucket413,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k413_0
  · exact hv.symm ▸ k413_1
  · exact hv.symm ▸ k413_2
  · exact hv.symm ▸ k413_3
  · exact hv.symm ▸ k413_4
  · exact hv.symm ▸ k413_5
  · exact hv.symm ▸ k413_6
  · exact hv.symm ▸ k413_7
  · exact hv.symm ▸ k413_8
#print axioms close413
end AK3.Cost13.Batch
