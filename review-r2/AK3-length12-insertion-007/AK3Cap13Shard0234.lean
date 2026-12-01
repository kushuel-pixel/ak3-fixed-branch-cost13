import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix234 : List Int := [-1,-1,6,6,6,-1]
private def w234_0 : List Int := [1,-6,-1,6,-1,-1,-1,-1,6,6,6,-1]
private theorem k234_0 : ClosedSkeleton12 w234_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_1 : List Int := [1,-6,1,6,-1,-1,-1,-1,6,6,6,-1]
private theorem k234_1 : ClosedSkeleton12 w234_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w234_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_1 28 (by decide +kernel))
private def w234_2 : List Int := [-1,6,6,1,6,-1,-1,-1,6,6,6,-1]
private theorem k234_2 : ClosedSkeleton12 w234_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w234_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_2 28 (by decide +kernel))
private def w234_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-1,6,6,6,-1]
private theorem k234_3 : ClosedSkeleton12 w234_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_4 : List Int := [-1,6,1,1,1,-6,-1,-1,6,6,6,-1]
private theorem k234_4 : ClosedSkeleton12 w234_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-1,6,6,6,-1]
private theorem k234_5 : ClosedSkeleton12 w234_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-1,6,6,6,-1]
private theorem k234_6 : ClosedSkeleton12 w234_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w234_6 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w234_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w234_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w234_7 : List Int := [1,1,1,-6,-1,6,-1,-1,6,6,6,-1]
private theorem k234_7 : ClosedSkeleton12 w234_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_8 : List Int := [-1,-6,1,1,1,6,-1,-1,6,6,6,-1]
private theorem k234_8 : ClosedSkeleton12 w234_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_9 : List Int := [-6,-1,6,6,6,6,-1,-1,6,6,6,-1]
private theorem k234_9 : ClosedSkeleton12 w234_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket234 : List (List Int) := [w234_0,w234_1,w234_2,w234_3,w234_4,w234_5,w234_6,w234_7,w234_8,w234_9]
private theorem cov234 : dfaShardWords suffix234 6 = bucket234 := by decide +kernel
theorem close234 (v : List Int) (hv : v ∈ dfaShardWords suffix234 6) : ClosedSkeleton12 v := by
  rw [cov234] at hv
  simp only [bucket234,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k234_0
  · exact hv.symm ▸ k234_1
  · exact hv.symm ▸ k234_2
  · exact hv.symm ▸ k234_3
  · exact hv.symm ▸ k234_4
  · exact hv.symm ▸ k234_5
  · exact hv.symm ▸ k234_6
  · exact hv.symm ▸ k234_7
  · exact hv.symm ▸ k234_8
  · exact hv.symm ▸ k234_9
#print axioms close234
end AK3.Cost13.Batch
