import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix435 : List Int := [-1,-6,1,1,6,1]
private def w435_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-6,1,1,6,1]
private theorem k435_0 : ClosedSkeleton12 w435_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-6,1,1,6,1]
private theorem k435_1 : ClosedSkeleton12 w435_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_2 : List Int := [1,6,6,6,-1,-1,-1,-6,1,1,6,1]
private theorem k435_2 : ClosedSkeleton12 w435_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-6,1,1,6,1]
private theorem k435_3 : ClosedSkeleton12 w435_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w435_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w435_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_3 28 (by decide +kernel))
private def w435_4 : List Int := [6,1,1,1,-6,-1,-1,-6,1,1,6,1]
private theorem k435_4 : ClosedSkeleton12 w435_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w435_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w435_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w435_4 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w435_4 28 gates3 roots3) links3 (by decide +kernel)))
private def w435_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-6,1,1,6,1]
private theorem k435_5 : ClosedSkeleton12 w435_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-6,1,1,6,1]
private theorem k435_6 : ClosedSkeleton12 w435_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_7 : List Int := [-6,1,1,1,6,-1,-1,-6,1,1,6,1]
private theorem k435_7 : ClosedSkeleton12 w435_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_8 : List Int := [1,1,-6,1,6,-1,-1,-6,1,1,6,1]
private theorem k435_8 : ClosedSkeleton12 w435_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-6,1,1,6,1]
private theorem k435_9 : ClosedSkeleton12 w435_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket435 : List (List Int) := [w435_0,w435_1,w435_2,w435_3,w435_4,w435_5,w435_6,w435_7,w435_8,w435_9]
private theorem cov435 : dfaShardWords suffix435 6 = bucket435 := by decide +kernel
theorem close435 (v : List Int) (hv : v ∈ dfaShardWords suffix435 6) : ClosedSkeleton12 v := by
  rw [cov435] at hv
  simp only [bucket435,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k435_0
  · exact hv.symm ▸ k435_1
  · exact hv.symm ▸ k435_2
  · exact hv.symm ▸ k435_3
  · exact hv.symm ▸ k435_4
  · exact hv.symm ▸ k435_5
  · exact hv.symm ▸ k435_6
  · exact hv.symm ▸ k435_7
  · exact hv.symm ▸ k435_8
  · exact hv.symm ▸ k435_9
#print axioms close435
end AK3.Cost13.Batch
