import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix535 : List Int := [-6,1,-6,-6,-1,-6]
private def w535_0 : List Int := [6,-1,-1,-1,6,-1,-6,1,-6,-6,-1,-6]
private theorem k535_0 : ClosedSkeleton12 w535_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_0 28 (by decide +kernel))
private def w535_1 : List Int := [6,1,1,1,6,-1,-6,1,-6,-6,-1,-6]
private theorem k535_1 : ClosedSkeleton12 w535_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_1 28 (by decide +kernel))
private def w535_2 : List Int := [-1,-1,-1,-6,1,1,-6,1,-6,-6,-1,-6]
private theorem k535_2 : ClosedSkeleton12 w535_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_3 : List Int := [1,1,1,-6,1,1,-6,1,-6,-6,-1,-6]
private theorem k535_3 : ClosedSkeleton12 w535_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_4 : List Int := [-6,1,-6,-6,-6,1,-6,1,-6,-6,-1,-6]
private theorem k535_4 : ClosedSkeleton12 w535_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w535_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 28 (by decide +kernel))
private def w535_5 : List Int := [-6,1,6,6,6,1,-6,1,-6,-6,-1,-6]
private theorem k535_5 : ClosedSkeleton12 w535_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_6 : List Int := [1,1,1,1,1,-6,-6,1,-6,-6,-1,-6]
private theorem k535_6 : ClosedSkeleton12 w535_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_7 : List Int := [6,6,-1,-6,-6,-6,-6,1,-6,-6,-1,-6]
private theorem k535_7 : ClosedSkeleton12 w535_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket535 : List (List Int) := [w535_0,w535_1,w535_2,w535_3,w535_4,w535_5,w535_6,w535_7]
private theorem cov535 : dfaShardWords suffix535 6 = bucket535 := by decide +kernel
theorem close535 (v : List Int) (hv : v ∈ dfaShardWords suffix535 6) : ClosedSkeleton12 v := by
  rw [cov535] at hv
  simp only [bucket535,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k535_0
  · exact hv.symm ▸ k535_1
  · exact hv.symm ▸ k535_2
  · exact hv.symm ▸ k535_3
  · exact hv.symm ▸ k535_4
  · exact hv.symm ▸ k535_5
  · exact hv.symm ▸ k535_6
  · exact hv.symm ▸ k535_7
#print axioms close535
end AK3.Cost13.Batch
