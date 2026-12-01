import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix83 : List Int := [6,-1,-1,-1,-6,-1]
private def w83_0 : List Int := [-1,-1,-1,-1,-1,-1,6,-1,-1,-1,-6,-1]
private theorem k83_0 : ClosedSkeleton12 w83_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_1 : List Int := [-6,1,1,6,-1,-1,6,-1,-1,-1,-6,-1]
private theorem k83_1 : ClosedSkeleton12 w83_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w83_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_1 28 (by decide +kernel))
private def w83_2 : List Int := [6,1,6,-1,-6,-1,6,-1,-1,-1,-6,-1]
private theorem k83_2 : ClosedSkeleton12 w83_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_2 28 (by decide +kernel))
private def w83_3 : List Int := [1,-6,-1,-1,6,-1,6,-1,-1,-1,-6,-1]
private theorem k83_3 : ClosedSkeleton12 w83_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w83_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_3 28 (by decide +kernel))
private def w83_4 : List Int := [1,-6,1,1,6,-1,6,-1,-1,-1,-6,-1]
private theorem k83_4 : ClosedSkeleton12 w83_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_5 : List Int := [1,1,1,1,1,1,6,-1,-1,-1,-6,-1]
private theorem k83_5 : ClosedSkeleton12 w83_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_6 : List Int := [6,6,-1,-6,-6,1,6,-1,-1,-1,-6,-1]
private theorem k83_6 : ClosedSkeleton12 w83_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_7 : List Int := [1,1,-6,-1,-1,6,6,-1,-1,-1,-6,-1]
private theorem k83_7 : ClosedSkeleton12 w83_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w83_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_7 28 (by decide +kernel))
private def w83_8 : List Int := [6,6,6,6,6,6,6,-1,-1,-1,-6,-1]
private theorem k83_8 : ClosedSkeleton12 w83_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket83 : List (List Int) := [w83_0,w83_1,w83_2,w83_3,w83_4,w83_5,w83_6,w83_7,w83_8]
private theorem cov83 : dfaShardWords suffix83 6 = bucket83 := by decide +kernel
theorem close83 (v : List Int) (hv : v ∈ dfaShardWords suffix83 6) : ClosedSkeleton12 v := by
  rw [cov83] at hv
  simp only [bucket83,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k83_0
  · exact hv.symm ▸ k83_1
  · exact hv.symm ▸ k83_2
  · exact hv.symm ▸ k83_3
  · exact hv.symm ▸ k83_4
  · exact hv.symm ▸ k83_5
  · exact hv.symm ▸ k83_6
  · exact hv.symm ▸ k83_7
  · exact hv.symm ▸ k83_8
#print axioms close83
end AK3.Cost13.Batch
