import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix243 : List Int := [1,1,1,1,1,1]
private def w243_0 : List Int := [-6,-1,6,1,1,1,1,1,1,1,1,1]
private theorem k243_0 : ClosedSkeleton12 w243_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_1 : List Int := [1,-6,-1,-6,-6,1,1,1,1,1,1,1]
private theorem k243_1 : ClosedSkeleton12 w243_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_2 : List Int := [1,-6,1,-6,-6,1,1,1,1,1,1,1]
private theorem k243_2 : ClosedSkeleton12 w243_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w243_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_2 28 (by decide +kernel))
private def w243_3 : List Int := [-1,-1,-6,-1,6,1,1,1,1,1,1,1]
private theorem k243_3 : ClosedSkeleton12 w243_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_4 : List Int := [-1,-1,-6,1,6,1,1,1,1,1,1,1]
private theorem k243_4 : ClosedSkeleton12 w243_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_5 : List Int := [-6,-6,-6,-6,-1,6,1,1,1,1,1,1]
private theorem k243_5 : ClosedSkeleton12 w243_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w243_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_5 28 (by decide +kernel))
def bucket243 : List (List Int) := [w243_0,w243_1,w243_2,w243_3,w243_4,w243_5]
private theorem cov243 : dfaShardWords suffix243 6 = bucket243 := by decide +kernel
theorem close243 (v : List Int) (hv : v ∈ dfaShardWords suffix243 6) : ClosedSkeleton12 v := by
  rw [cov243] at hv
  simp only [bucket243,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k243_0
  · exact hv.symm ▸ k243_1
  · exact hv.symm ▸ k243_2
  · exact hv.symm ▸ k243_3
  · exact hv.symm ▸ k243_4
  · exact hv.symm ▸ k243_5
#print axioms close243
end AK3.Cost13.Batch
