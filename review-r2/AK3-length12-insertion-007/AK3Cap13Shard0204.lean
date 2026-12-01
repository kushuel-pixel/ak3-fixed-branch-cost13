import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix204 : List Int := [-1,-6,-6,1,6,-1]
private def w204_0 : List Int := [-6,-1,6,6,-1,-1,-1,-6,-6,1,6,-1]
private theorem k204_0 : ClosedSkeleton12 w204_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_1 : List Int := [1,-6,-6,-1,-6,-1,-1,-6,-6,1,6,-1]
private theorem k204_1 : ClosedSkeleton12 w204_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,-6,-6,1,6,-1]
private theorem k204_2 : ClosedSkeleton12 w204_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_3 : List Int := [6,6,-1,-6,1,-6,-1,-6,-6,1,6,-1]
private theorem k204_3 : ClosedSkeleton12 w204_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w204_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w204_3 28 gates3 roots3) links3 (by decide +kernel)))
private def w204_4 : List Int := [1,1,6,1,-6,-6,-1,-6,-6,1,6,-1]
private theorem k204_4 : ClosedSkeleton12 w204_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_5 : List Int := [-1,6,1,-6,-6,-6,-1,-6,-6,1,6,-1]
private theorem k204_5 : ClosedSkeleton12 w204_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w204_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_5 28 (by decide +kernel))
private def w204_6 : List Int := [-6,-1,-6,-1,-1,6,-1,-6,-6,1,6,-1]
private theorem k204_6 : ClosedSkeleton12 w204_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w204_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_6 28 (by decide +kernel))
private def w204_7 : List Int := [6,6,-1,-6,1,6,-1,-6,-6,1,6,-1]
private theorem k204_7 : ClosedSkeleton12 w204_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_8 : List Int := [1,1,6,1,6,6,-1,-6,-6,1,6,-1]
private theorem k204_8 : ClosedSkeleton12 w204_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_9 : List Int := [-1,6,1,6,6,6,-1,-6,-6,1,6,-1]
private theorem k204_9 : ClosedSkeleton12 w204_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket204 : List (List Int) := [w204_0,w204_1,w204_2,w204_3,w204_4,w204_5,w204_6,w204_7,w204_8,w204_9]
private theorem cov204 : dfaShardWords suffix204 6 = bucket204 := by decide +kernel
theorem close204 (v : List Int) (hv : v ∈ dfaShardWords suffix204 6) : ClosedSkeleton12 v := by
  rw [cov204] at hv
  simp only [bucket204,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k204_0
  · exact hv.symm ▸ k204_1
  · exact hv.symm ▸ k204_2
  · exact hv.symm ▸ k204_3
  · exact hv.symm ▸ k204_4
  · exact hv.symm ▸ k204_5
  · exact hv.symm ▸ k204_6
  · exact hv.symm ▸ k204_7
  · exact hv.symm ▸ k204_8
  · exact hv.symm ▸ k204_9
#print axioms close204
end AK3.Cost13.Batch
