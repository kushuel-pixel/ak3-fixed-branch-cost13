import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix731 : List Int := [6,-1,-1,-1,-1,6]
private def w731_0 : List Int := [-6,-6,-1,-6,-1,-1,6,-1,-1,-1,-1,6]
private theorem k731_0 : ClosedSkeleton12 w731_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w731_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w731_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w731_0 28 (by decide +kernel))
private def w731_1 : List Int := [-6,-6,-1,6,-1,-1,6,-1,-1,-1,-1,6]
private theorem k731_1 : ClosedSkeleton12 w731_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_2 : List Int := [-1,-1,6,1,-6,-1,6,-1,-1,-1,-1,6]
private theorem k731_2 : ClosedSkeleton12 w731_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w731_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w731_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_2 28 (by decide +kernel))
private def w731_3 : List Int := [6,1,-6,-6,-6,-1,6,-1,-1,-1,-1,6]
private theorem k731_3 : ClosedSkeleton12 w731_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_4 : List Int := [1,6,1,6,6,-1,6,-1,-1,-1,-1,6]
private theorem k731_4 : ClosedSkeleton12 w731_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_5 : List Int := [6,1,6,6,6,-1,6,-1,-1,-1,-1,6]
private theorem k731_5 : ClosedSkeleton12 w731_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_6 : List Int := [6,-1,-6,-6,-6,1,6,-1,-1,-1,-1,6]
private theorem k731_6 : ClosedSkeleton12 w731_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_7 : List Int := [6,-1,6,6,6,1,6,-1,-1,-1,-1,6]
private theorem k731_7 : ClosedSkeleton12 w731_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_8 : List Int := [-6,1,1,6,1,6,6,-1,-1,-1,-1,6]
private theorem k731_8 : ClosedSkeleton12 w731_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w731_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w731_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w731_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_8 28 (by decide +kernel))
private def w731_9 : List Int := [-1,-6,-1,-1,6,6,6,-1,-1,-1,-1,6]
private theorem k731_9 : ClosedSkeleton12 w731_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket731 : List (List Int) := [w731_0,w731_1,w731_2,w731_3,w731_4,w731_5,w731_6,w731_7,w731_8,w731_9]
private theorem cov731 : dfaShardWords suffix731 6 = bucket731 := by decide +kernel
theorem close731 (v : List Int) (hv : v ∈ dfaShardWords suffix731 6) : ClosedSkeleton12 v := by
  rw [cov731] at hv
  simp only [bucket731,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k731_0
  · exact hv.symm ▸ k731_1
  · exact hv.symm ▸ k731_2
  · exact hv.symm ▸ k731_3
  · exact hv.symm ▸ k731_4
  · exact hv.symm ▸ k731_5
  · exact hv.symm ▸ k731_6
  · exact hv.symm ▸ k731_7
  · exact hv.symm ▸ k731_8
  · exact hv.symm ▸ k731_9
#print axioms close731
end AK3.Cost13.Batch
