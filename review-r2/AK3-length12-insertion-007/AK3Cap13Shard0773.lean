import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix773 : List Int := [6,6,1,-6,-1,6]
private def w773_0 : List Int := [1,1,6,-1,-1,-1,6,6,1,-6,-1,6]
private theorem k773_0 : ClosedSkeleton12 w773_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_1 : List Int := [1,6,-1,-6,-1,-1,6,6,1,-6,-1,6]
private theorem k773_1 : ClosedSkeleton12 w773_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_1 28 (by decide +kernel))
private def w773_2 : List Int := [-1,-6,-6,1,-6,-1,6,6,1,-6,-1,6]
private theorem k773_2 : ClosedSkeleton12 w773_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_3 : List Int := [-1,-6,-6,1,6,-1,6,6,1,-6,-1,6]
private theorem k773_3 : ClosedSkeleton12 w773_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_4 : List Int := [1,1,6,1,1,1,6,6,1,-6,-1,6]
private theorem k773_4 : ClosedSkeleton12 w773_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_5 : List Int := [-1,6,1,-6,1,1,6,6,1,-6,-1,6]
private theorem k773_5 : ClosedSkeleton12 w773_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_6 : List Int := [-1,6,1,6,1,1,6,6,1,-6,-1,6]
private theorem k773_6 : ClosedSkeleton12 w773_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w773_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_6 28 (by decide +kernel))
private def w773_7 : List Int := [1,-6,-6,-1,-6,1,6,6,1,-6,-1,6]
private theorem k773_7 : ClosedSkeleton12 w773_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w773_7 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w773_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_7 28 (by decide +kernel))
private def w773_8 : List Int := [1,-6,-6,-6,1,6,6,6,1,-6,-1,6]
private theorem k773_8 : ClosedSkeleton12 w773_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_9 : List Int := [1,6,6,6,1,6,6,6,1,-6,-1,6]
private theorem k773_9 : ClosedSkeleton12 w773_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w773_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_9 28 (by decide +kernel))
def bucket773 : List (List Int) := [w773_0,w773_1,w773_2,w773_3,w773_4,w773_5,w773_6,w773_7,w773_8,w773_9]
private theorem cov773 : dfaShardWords suffix773 6 = bucket773 := by decide +kernel
theorem close773 (v : List Int) (hv : v ∈ dfaShardWords suffix773 6) : ClosedSkeleton12 v := by
  rw [cov773] at hv
  simp only [bucket773,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k773_0
  · exact hv.symm ▸ k773_1
  · exact hv.symm ▸ k773_2
  · exact hv.symm ▸ k773_3
  · exact hv.symm ▸ k773_4
  · exact hv.symm ▸ k773_5
  · exact hv.symm ▸ k773_6
  · exact hv.symm ▸ k773_7
  · exact hv.symm ▸ k773_8
  · exact hv.symm ▸ k773_9
#print axioms close773
end AK3.Cost13.Batch
