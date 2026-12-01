import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix417 : List Int := [1,1,-6,-1,6,1]
private def w417_0 : List Int := [6,1,6,-1,-6,1,1,1,-6,-1,6,1]
private theorem k417_0 : ClosedSkeleton12 w417_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w417_1 : List Int := [1,-6,-1,-1,6,1,1,1,-6,-1,6,1]
private theorem k417_1 : ClosedSkeleton12 w417_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_1 28 (by decide +kernel))
private def w417_2 : List Int := [1,-6,1,1,6,1,1,1,-6,-1,6,1]
private theorem k417_2 : ClosedSkeleton12 w417_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w417_3 : List Int := [-1,6,1,-6,-1,-6,1,1,-6,-1,6,1]
private theorem k417_3 : ClosedSkeleton12 w417_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 28 (by decide +kernel))
private def w417_4 : List Int := [-1,6,1,6,-1,-6,1,1,-6,-1,6,1]
private theorem k417_4 : ClosedSkeleton12 w417_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w417_5 : List Int := [1,6,-1,-6,1,-6,1,1,-6,-1,6,1]
private theorem k417_5 : ClosedSkeleton12 w417_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 28 (by decide +kernel))
private def w417_6 : List Int := [6,6,1,1,-6,-6,1,1,-6,-1,6,1]
private theorem k417_6 : ClosedSkeleton12 w417_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w417_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_6 28 (by decide +kernel))
private def w417_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,-6,-1,6,1]
private theorem k417_7 : ClosedSkeleton12 w417_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket417 : List (List Int) := [w417_0,w417_1,w417_2,w417_3,w417_4,w417_5,w417_6,w417_7]
private theorem cov417 : dfaShardWords suffix417 6 = bucket417 := by decide +kernel
theorem close417 (v : List Int) (hv : v ∈ dfaShardWords suffix417 6) : ClosedSkeleton12 v := by
  rw [cov417] at hv
  simp only [bucket417,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k417_0
  · exact hv.symm ▸ k417_1
  · exact hv.symm ▸ k417_2
  · exact hv.symm ▸ k417_3
  · exact hv.symm ▸ k417_4
  · exact hv.symm ▸ k417_5
  · exact hv.symm ▸ k417_6
  · exact hv.symm ▸ k417_7
#print axioms close417
end AK3.Cost13.Batch
