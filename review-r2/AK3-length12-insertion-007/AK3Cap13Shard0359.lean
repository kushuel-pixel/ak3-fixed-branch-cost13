import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix359 : List Int := [6,6,1,1,-6,1]
private def w359_0 : List Int := [-1,-6,-1,-6,-1,-1,6,6,1,1,-6,1]
private theorem k359_0 : ClosedSkeleton12 w359_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_1 : List Int := [-6,1,6,6,-1,-1,6,6,1,1,-6,1]
private theorem k359_1 : ClosedSkeleton12 w359_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_2 : List Int := [-1,-6,-6,-1,-6,-1,6,6,1,1,-6,1]
private theorem k359_2 : ClosedSkeleton12 w359_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_3 : List Int := [1,-6,-6,-1,6,-1,6,6,1,1,-6,1]
private theorem k359_3 : ClosedSkeleton12 w359_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w359_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_3 28 (by decide +kernel))
private def w359_4 : List Int := [-1,6,-1,-6,1,1,6,6,1,1,-6,1]
private theorem k359_4 : ClosedSkeleton12 w359_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w359_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w359_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_4 28 (by decide +kernel))
private def w359_5 : List Int := [1,6,-1,6,1,1,6,6,1,1,-6,1]
private theorem k359_5 : ClosedSkeleton12 w359_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_6 : List Int := [6,6,-1,-1,-6,1,6,6,1,1,-6,1]
private theorem k359_6 : ClosedSkeleton12 w359_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w359_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w359_6 28 (by decide +kernel))
private def w359_7 : List Int := [-1,6,6,-1,-6,1,6,6,1,1,-6,1]
private theorem k359_7 : ClosedSkeleton12 w359_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w359_8 : List Int := [-6,-1,-1,6,6,1,6,6,1,1,-6,1]
private theorem k359_8 : ClosedSkeleton12 w359_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket359 : List (List Int) := [w359_0,w359_1,w359_2,w359_3,w359_4,w359_5,w359_6,w359_7,w359_8]
private theorem cov359 : dfaShardWords suffix359 6 = bucket359 := by decide +kernel
theorem close359 (v : List Int) (hv : v ∈ dfaShardWords suffix359 6) : ClosedSkeleton12 v := by
  rw [cov359] at hv
  simp only [bucket359,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k359_0
  · exact hv.symm ▸ k359_1
  · exact hv.symm ▸ k359_2
  · exact hv.symm ▸ k359_3
  · exact hv.symm ▸ k359_4
  · exact hv.symm ▸ k359_5
  · exact hv.symm ▸ k359_6
  · exact hv.symm ▸ k359_7
  · exact hv.symm ▸ k359_8
#print axioms close359
end AK3.Cost13.Batch
