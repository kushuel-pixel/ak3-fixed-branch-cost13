import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix803 : List Int := [6,-1,6,6,-1,6]
private def w803_0 : List Int := [1,-6,-1,-1,-1,-1,6,-1,6,6,-1,6]
private theorem k803_0 : ClosedSkeleton12 w803_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_1 : List Int := [-6,-6,-6,1,-6,-1,6,-1,6,6,-1,6]
private theorem k803_1 : ClosedSkeleton12 w803_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w803_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_1 28 (by decide +kernel))
private def w803_2 : List Int := [6,6,6,1,-6,-1,6,-1,6,6,-1,6]
private theorem k803_2 : ClosedSkeleton12 w803_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_3 : List Int := [1,-6,1,1,1,1,6,-1,6,6,-1,6]
private theorem k803_3 : ClosedSkeleton12 w803_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_4 : List Int := [-6,-6,-6,1,-6,1,6,-1,6,6,-1,6]
private theorem k803_4 : ClosedSkeleton12 w803_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_5 : List Int := [6,6,6,1,-6,1,6,-1,6,6,-1,6]
private theorem k803_5 : ClosedSkeleton12 w803_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_5 28 (by decide +kernel))
private def w803_6 : List Int := [6,-1,-1,6,-1,6,6,-1,6,6,-1,6]
private theorem k803_6 : ClosedSkeleton12 w803_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w803_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w803_7 : List Int := [-6,-1,6,-1,6,6,6,-1,6,6,-1,6]
private theorem k803_7 : ClosedSkeleton12 w803_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w803_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 28 (by decide +kernel))
private def w803_8 : List Int := [1,6,6,6,6,6,6,-1,6,6,-1,6]
private theorem k803_8 : ClosedSkeleton12 w803_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket803 : List (List Int) := [w803_0,w803_1,w803_2,w803_3,w803_4,w803_5,w803_6,w803_7,w803_8]
private theorem cov803 : dfaShardWords suffix803 6 = bucket803 := by decide +kernel
theorem close803 (v : List Int) (hv : v ∈ dfaShardWords suffix803 6) : ClosedSkeleton12 v := by
  rw [cov803] at hv
  simp only [bucket803,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k803_0
  · exact hv.symm ▸ k803_1
  · exact hv.symm ▸ k803_2
  · exact hv.symm ▸ k803_3
  · exact hv.symm ▸ k803_4
  · exact hv.symm ▸ k803_5
  · exact hv.symm ▸ k803_6
  · exact hv.symm ▸ k803_7
  · exact hv.symm ▸ k803_8
#print axioms close803
end AK3.Cost13.Batch
