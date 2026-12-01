import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix505 : List Int := [-6,-1,6,-1,-1,-6]
private def w505_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-1,6,-1,-1,-6]
private theorem k505_0 : ClosedSkeleton12 w505_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w505_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_0 28 (by decide +kernel))
private def w505_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-1,6,-1,-1,-6]
private theorem k505_1 : ClosedSkeleton12 w505_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_1 28 (by decide +kernel))
private def w505_2 : List Int := [6,6,6,6,6,1,-6,-1,6,-1,-1,-6]
private theorem k505_2 : ClosedSkeleton12 w505_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w505_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w505_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_2 28 (by decide +kernel))
private def w505_3 : List Int := [-6,1,6,-1,-1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_3 : ClosedSkeleton12 w505_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w505_4 : List Int := [6,6,1,6,-1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_4 : ClosedSkeleton12 w505_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w505_5 : List Int := [-6,1,6,1,1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_5 : ClosedSkeleton12 w505_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_5 28 (by decide +kernel))
private def w505_6 : List Int := [6,6,1,6,1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_6 : ClosedSkeleton12 w505_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w505_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-1,6,-1,-1,-6]
private theorem k505_7 : ClosedSkeleton12 w505_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket505 : List (List Int) := [w505_0,w505_1,w505_2,w505_3,w505_4,w505_5,w505_6,w505_7]
private theorem cov505 : dfaShardWords suffix505 6 = bucket505 := by decide +kernel
theorem close505 (v : List Int) (hv : v ∈ dfaShardWords suffix505 6) : ClosedSkeleton12 v := by
  rw [cov505] at hv
  simp only [bucket505,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k505_0
  · exact hv.symm ▸ k505_1
  · exact hv.symm ▸ k505_2
  · exact hv.symm ▸ k505_3
  · exact hv.symm ▸ k505_4
  · exact hv.symm ▸ k505_5
  · exact hv.symm ▸ k505_6
  · exact hv.symm ▸ k505_7
#print axioms close505
end AK3.Cost13.Batch
