import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix892 : List Int := [-6,-1,-1,-1,6,6]
private def w892_0 : List Int := [1,1,-6,-1,-1,-1,-6,-1,-1,-1,6,6]
private theorem k892_0 : ClosedSkeleton12 w892_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_0 28 (by decide +kernel))
private def w892_1 : List Int := [6,6,6,6,6,-1,-6,-1,-1,-1,6,6]
private theorem k892_1 : ClosedSkeleton12 w892_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w892_2 : List Int := [-6,1,1,1,1,1,-6,-1,-1,-1,6,6]
private theorem k892_2 : ClosedSkeleton12 w892_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w892_3 : List Int := [1,1,-6,1,1,1,-6,-1,-1,-1,6,6]
private theorem k892_3 : ClosedSkeleton12 w892_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_3 28 (by decide +kernel))
private def w892_4 : List Int := [1,-6,-6,-6,1,-6,-6,-1,-1,-1,6,6]
private theorem k892_4 : ClosedSkeleton12 w892_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_4 28 (by decide +kernel))
private def w892_5 : List Int := [1,6,6,6,1,-6,-6,-1,-1,-1,6,6]
private theorem k892_5 : ClosedSkeleton12 w892_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_5 28 (by decide +kernel))
def bucket892 : List (List Int) := [w892_0,w892_1,w892_2,w892_3,w892_4,w892_5]
private theorem cov892 : dfaShardWords suffix892 6 = bucket892 := by decide +kernel
theorem close892 (v : List Int) (hv : v ∈ dfaShardWords suffix892 6) : ClosedSkeleton12 v := by
  rw [cov892] at hv
  simp only [bucket892,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k892_0
  · exact hv.symm ▸ k892_1
  · exact hv.symm ▸ k892_2
  · exact hv.symm ▸ k892_3
  · exact hv.symm ▸ k892_4
  · exact hv.symm ▸ k892_5
#print axioms close892
end AK3.Cost13.Batch
