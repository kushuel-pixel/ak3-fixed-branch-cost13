import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix721 : List Int := [-6,-1,-6,-6,-6,-6]
private def w721_0 : List Int := [-6,-1,6,6,-1,-1,-6,-1,-6,-6,-6,-6]
private theorem k721_0 : ClosedSkeleton12 w721_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_1 : List Int := [1,-6,-6,-1,-6,-1,-6,-1,-6,-6,-6,-6]
private theorem k721_1 : ClosedSkeleton12 w721_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_2 : List Int := [1,6,-1,-6,1,1,-6,-1,-6,-6,-6,-6]
private theorem k721_2 : ClosedSkeleton12 w721_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w721_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_2 28 (by decide +kernel))
private def w721_3 : List Int := [6,6,1,1,-6,1,-6,-1,-6,-6,-6,-6]
private theorem k721_3 : ClosedSkeleton12 w721_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w721_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_3 28 (by decide +kernel))
private def w721_4 : List Int := [-1,-1,-1,-1,6,1,-6,-1,-6,-6,-6,-6]
private theorem k721_4 : ClosedSkeleton12 w721_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_5 : List Int := [-6,1,1,6,6,1,-6,-1,-6,-6,-6,-6]
private theorem k721_5 : ClosedSkeleton12 w721_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_6 : List Int := [-6,-1,-6,-1,-1,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_6 : ClosedSkeleton12 w721_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_7 : List Int := [6,6,-1,-6,1,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_7 : ClosedSkeleton12 w721_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_8 : List Int := [1,1,6,1,-6,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_8 : ClosedSkeleton12 w721_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_9 : List Int := [-1,6,1,-6,-6,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_9 : ClosedSkeleton12 w721_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w721_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w721_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_9 28 (by decide +kernel))
def bucket721 : List (List Int) := [w721_0,w721_1,w721_2,w721_3,w721_4,w721_5,w721_6,w721_7,w721_8,w721_9]
private theorem cov721 : dfaShardWords suffix721 6 = bucket721 := by decide +kernel
theorem close721 (v : List Int) (hv : v ∈ dfaShardWords suffix721 6) : ClosedSkeleton12 v := by
  rw [cov721] at hv
  simp only [bucket721,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k721_0
  · exact hv.symm ▸ k721_1
  · exact hv.symm ▸ k721_2
  · exact hv.symm ▸ k721_3
  · exact hv.symm ▸ k721_4
  · exact hv.symm ▸ k721_5
  · exact hv.symm ▸ k721_6
  · exact hv.symm ▸ k721_7
  · exact hv.symm ▸ k721_8
  · exact hv.symm ▸ k721_9
#print axioms close721
end AK3.Cost13.Batch
