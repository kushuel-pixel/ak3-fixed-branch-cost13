import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix946 : List Int := [-6,-1,-1,6,6,6]
private def w946_0 : List Int := [-6,-6,1,6,1,1,-6,-1,-1,6,6,6]
private theorem k946_0 : ClosedSkeleton12 w946_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w946_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w946_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_0 28 (by decide +kernel))
private def w946_1 : List Int := [-1,6,-1,-6,-6,1,-6,-1,-1,6,6,6]
private theorem k946_1 : ClosedSkeleton12 w946_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_2 : List Int := [1,1,6,-1,6,1,-6,-1,-1,6,6,6]
private theorem k946_2 : ClosedSkeleton12 w946_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_3 : List Int := [1,6,6,-1,-1,-6,-6,-1,-1,6,6,6]
private theorem k946_3 : ClosedSkeleton12 w946_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_4 : List Int := [-1,-1,6,6,-1,-6,-6,-1,-1,6,6,6]
private theorem k946_4 : ClosedSkeleton12 w946_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w946_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 28 (by decide +kernel))
private def w946_5 : List Int := [1,6,6,1,1,-6,-6,-1,-1,6,6,6]
private theorem k946_5 : ClosedSkeleton12 w946_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w946_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w946_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w946_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_5 28 (by decide +kernel))
private def w946_6 : List Int := [-1,-1,6,6,1,-6,-6,-1,-1,6,6,6]
private theorem k946_6 : ClosedSkeleton12 w946_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-1,-1,6,6,6]
private theorem k946_7 : ClosedSkeleton12 w946_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-1,-1,6,6,6]
private theorem k946_8 : ClosedSkeleton12 w946_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket946 : List (List Int) := [w946_0,w946_1,w946_2,w946_3,w946_4,w946_5,w946_6,w946_7,w946_8]
private theorem cov946 : dfaShardWords suffix946 6 = bucket946 := by decide +kernel
theorem close946 (v : List Int) (hv : v ∈ dfaShardWords suffix946 6) : ClosedSkeleton12 v := by
  rw [cov946] at hv
  simp only [bucket946,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k946_0
  · exact hv.symm ▸ k946_1
  · exact hv.symm ▸ k946_2
  · exact hv.symm ▸ k946_3
  · exact hv.symm ▸ k946_4
  · exact hv.symm ▸ k946_5
  · exact hv.symm ▸ k946_6
  · exact hv.symm ▸ k946_7
  · exact hv.symm ▸ k946_8
#print axioms close946
end AK3.Cost13.Batch
