import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix321 : List Int := [-1,6,6,6,1,1]
private def w321_0 : List Int := [6,6,-1,-6,-6,-1,-1,6,6,6,1,1]
private theorem k321_0 : ClosedSkeleton12 w321_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_1 : List Int := [6,1,-6,-6,-1,-6,-1,6,6,6,1,1]
private theorem k321_1 : ClosedSkeleton12 w321_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_2 : List Int := [-1,6,-1,6,1,-6,-1,6,6,6,1,1]
private theorem k321_2 : ClosedSkeleton12 w321_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w321_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w321_2 28 (by decide +kernel))
private def w321_3 : List Int := [1,6,6,-1,-6,-6,-1,6,6,6,1,1]
private theorem k321_3 : ClosedSkeleton12 w321_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_4 : List Int := [1,6,6,1,-6,-6,-1,6,6,6,1,1]
private theorem k321_4 : ClosedSkeleton12 w321_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_5 : List Int := [-1,-1,-6,-1,-1,6,-1,6,6,6,1,1]
private theorem k321_5 : ClosedSkeleton12 w321_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w321_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w321_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w321_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w321_6 : List Int := [-1,-1,-6,1,1,6,-1,6,6,6,1,1]
private theorem k321_6 : ClosedSkeleton12 w321_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket321 : List (List Int) := [w321_0,w321_1,w321_2,w321_3,w321_4,w321_5,w321_6]
private theorem cov321 : dfaShardWords suffix321 6 = bucket321 := by decide +kernel
theorem close321 (v : List Int) (hv : v ∈ dfaShardWords suffix321 6) : ClosedSkeleton12 v := by
  rw [cov321] at hv
  simp only [bucket321,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k321_0
  · exact hv.symm ▸ k321_1
  · exact hv.symm ▸ k321_2
  · exact hv.symm ▸ k321_3
  · exact hv.symm ▸ k321_4
  · exact hv.symm ▸ k321_5
  · exact hv.symm ▸ k321_6
#print axioms close321
end AK3.Cost13.Batch
