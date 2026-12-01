import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix381 : List Int := [-1,-6,-1,-6,-6,1]
private def w381_0 : List Int := [6,-1,-6,1,-6,-1,-1,-6,-1,-6,-6,1]
private theorem k381_0 : ClosedSkeleton12 w381_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w381_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_0 28 (by decide +kernel))
private def w381_1 : List Int := [6,-1,6,1,-6,-1,-1,-6,-1,-6,-6,1]
private theorem k381_1 : ClosedSkeleton12 w381_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-6,-1,-6,-6,1]
private theorem k381_2 : ClosedSkeleton12 w381_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w381_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_2 28 (by decide +kernel))
private def w381_3 : List Int := [-1,6,1,-6,-1,-6,-1,-6,-1,-6,-6,1]
private theorem k381_3 : ClosedSkeleton12 w381_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_4 : List Int := [-1,6,1,6,-1,-6,-1,-6,-1,-6,-6,1]
private theorem k381_4 : ClosedSkeleton12 w381_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_5 : List Int := [1,6,-1,-6,1,-6,-1,-6,-1,-6,-6,1]
private theorem k381_5 : ClosedSkeleton12 w381_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 28 (by decide +kernel))
private def w381_6 : List Int := [6,6,1,1,-6,-6,-1,-6,-1,-6,-6,1]
private theorem k381_6 : ClosedSkeleton12 w381_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-6,-1,-6,-6,1]
private theorem k381_7 : ClosedSkeleton12 w381_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket381 : List (List Int) := [w381_0,w381_1,w381_2,w381_3,w381_4,w381_5,w381_6,w381_7]
private theorem cov381 : dfaShardWords suffix381 6 = bucket381 := by decide +kernel
theorem close381 (v : List Int) (hv : v ∈ dfaShardWords suffix381 6) : ClosedSkeleton12 v := by
  rw [cov381] at hv
  simp only [bucket381,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k381_0
  · exact hv.symm ▸ k381_1
  · exact hv.symm ▸ k381_2
  · exact hv.symm ▸ k381_3
  · exact hv.symm ▸ k381_4
  · exact hv.symm ▸ k381_5
  · exact hv.symm ▸ k381_6
  · exact hv.symm ▸ k381_7
#print axioms close381
end AK3.Cost13.Batch
