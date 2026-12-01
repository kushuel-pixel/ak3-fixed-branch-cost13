import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix628 : List Int := [1,6,-1,6,1,-6]
private def w628_0 : List Int := [-6,1,6,1,1,1,1,6,-1,6,1,-6]
private theorem k628_0 : ClosedSkeleton12 w628_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_0 28 (by decide +kernel))
private def w628_1 : List Int := [6,6,1,6,1,1,1,6,-1,6,1,-6]
private theorem k628_1 : ClosedSkeleton12 w628_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_2 : List Int := [-1,-6,-1,-6,-6,1,1,6,-1,6,1,-6]
private theorem k628_2 : ClosedSkeleton12 w628_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_3 : List Int := [1,1,-6,-1,6,1,1,6,-1,6,1,-6]
private theorem k628_3 : ClosedSkeleton12 w628_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_3 28 (by decide +kernel))
private def w628_4 : List Int := [6,-1,-1,-6,-1,-6,1,6,-1,6,1,-6]
private theorem k628_4 : ClosedSkeleton12 w628_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_5 : List Int := [-1,-6,1,1,-6,-6,1,6,-1,6,1,-6]
private theorem k628_5 : ClosedSkeleton12 w628_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 28 (by decide +kernel))
private def w628_6 : List Int := [1,1,6,6,-1,6,1,6,-1,6,1,-6]
private theorem k628_6 : ClosedSkeleton12 w628_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 28 (by decide +kernel))
private def w628_7 : List Int := [-1,6,6,1,1,6,1,6,-1,6,1,-6]
private theorem k628_7 : ClosedSkeleton12 w628_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w628_7 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w628_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_7 28 (by decide +kernel))
private def w628_8 : List Int := [-6,-6,-6,-6,1,6,1,6,-1,6,1,-6]
private theorem k628_8 : ClosedSkeleton12 w628_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_9 : List Int := [6,1,-6,-1,6,6,1,6,-1,6,1,-6]
private theorem k628_9 : ClosedSkeleton12 w628_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket628 : List (List Int) := [w628_0,w628_1,w628_2,w628_3,w628_4,w628_5,w628_6,w628_7,w628_8,w628_9]
private theorem cov628 : dfaShardWords suffix628 6 = bucket628 := by decide +kernel
theorem close628 (v : List Int) (hv : v ∈ dfaShardWords suffix628 6) : ClosedSkeleton12 v := by
  rw [cov628] at hv
  simp only [bucket628,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k628_0
  · exact hv.symm ▸ k628_1
  · exact hv.symm ▸ k628_2
  · exact hv.symm ▸ k628_3
  · exact hv.symm ▸ k628_4
  · exact hv.symm ▸ k628_5
  · exact hv.symm ▸ k628_6
  · exact hv.symm ▸ k628_7
  · exact hv.symm ▸ k628_8
  · exact hv.symm ▸ k628_9
#print axioms close628
end AK3.Cost13.Batch
