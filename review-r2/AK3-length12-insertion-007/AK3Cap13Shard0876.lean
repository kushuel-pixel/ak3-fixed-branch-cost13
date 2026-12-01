import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix876 : List Int := [-1,-6,1,6,1,6]
private def w876_0 : List Int := [-6,-1,-6,-1,-1,-1,-1,-6,1,6,1,6]
private theorem k876_0 : ClosedSkeleton12 w876_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_1 : List Int := [1,1,6,1,-6,-1,-1,-6,1,6,1,6]
private theorem k876_1 : ClosedSkeleton12 w876_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_2 : List Int := [-1,6,1,-6,-6,-1,-1,-6,1,6,1,6]
private theorem k876_2 : ClosedSkeleton12 w876_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_3 : List Int := [1,1,6,1,6,-1,-1,-6,1,6,1,6]
private theorem k876_3 : ClosedSkeleton12 w876_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_4 : List Int := [-1,6,1,6,6,-1,-1,-6,1,6,1,6]
private theorem k876_4 : ClosedSkeleton12 w876_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_4 28 (by decide +kernel))
private def w876_5 : List Int := [-6,-6,-6,-6,-1,-6,-1,-6,1,6,1,6]
private theorem k876_5 : ClosedSkeleton12 w876_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_6 : List Int := [-1,-6,-6,-6,-6,-6,-1,-6,1,6,1,6]
private theorem k876_6 : ClosedSkeleton12 w876_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_7 : List Int := [1,1,1,1,1,6,-1,-6,1,6,1,6]
private theorem k876_7 : ClosedSkeleton12 w876_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 28 (by decide +kernel))
def bucket876 : List (List Int) := [w876_0,w876_1,w876_2,w876_3,w876_4,w876_5,w876_6,w876_7]
private theorem cov876 : dfaShardWords suffix876 6 = bucket876 := by decide +kernel
theorem close876 (v : List Int) (hv : v ∈ dfaShardWords suffix876 6) : ClosedSkeleton12 v := by
  rw [cov876] at hv
  simp only [bucket876,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k876_0
  · exact hv.symm ▸ k876_1
  · exact hv.symm ▸ k876_2
  · exact hv.symm ▸ k876_3
  · exact hv.symm ▸ k876_4
  · exact hv.symm ▸ k876_5
  · exact hv.symm ▸ k876_6
  · exact hv.symm ▸ k876_7
#print axioms close876
end AK3.Cost13.Batch
