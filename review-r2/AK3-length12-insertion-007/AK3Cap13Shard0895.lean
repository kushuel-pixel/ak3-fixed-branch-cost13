import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix895 : List Int := [1,-6,-1,-1,6,6]
private def w895_0 : List Int := [1,-6,-1,-1,-6,1,1,-6,-1,-1,6,6]
private theorem k895_0 : ClosedSkeleton12 w895_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_1 : List Int := [1,-6,1,1,-6,1,1,-6,-1,-1,6,6]
private theorem k895_1 : ClosedSkeleton12 w895_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w895_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w895_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w895_1 28 (by decide +kernel))
private def w895_2 : List Int := [-6,-1,6,-1,6,1,1,-6,-1,-1,6,6]
private theorem k895_2 : ClosedSkeleton12 w895_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_3 : List Int := [1,6,6,6,6,1,1,-6,-1,-1,6,6]
private theorem k895_3 : ClosedSkeleton12 w895_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_4 : List Int := [-1,6,-1,-6,-1,-6,1,-6,-1,-1,6,6]
private theorem k895_4 : ClosedSkeleton12 w895_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_5 : List Int := [1,6,-1,6,-1,-6,1,-6,-1,-1,6,6]
private theorem k895_5 : ClosedSkeleton12 w895_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_6 : List Int := [-1,-6,-1,-6,1,-6,1,-6,-1,-1,6,6]
private theorem k895_6 : ClosedSkeleton12 w895_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_7 : List Int := [-6,1,6,6,1,-6,1,-6,-1,-1,6,6]
private theorem k895_7 : ClosedSkeleton12 w895_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_8 : List Int := [-6,-6,-1,-1,-6,-6,1,-6,-1,-1,6,6]
private theorem k895_8 : ClosedSkeleton12 w895_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w895_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w895_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_8 28 (by decide +kernel))
private def w895_9 : List Int := [6,-1,-6,-6,-1,6,1,-6,-1,-1,6,6]
private theorem k895_9 : ClosedSkeleton12 w895_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_10 : List Int := [6,-1,6,6,-1,6,1,-6,-1,-1,6,6]
private theorem k895_10 : ClosedSkeleton12 w895_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_11 : List Int := [6,1,1,1,1,6,1,-6,-1,-1,6,6]
private theorem k895_11 : ClosedSkeleton12 w895_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_12 : List Int := [-1,-6,1,-6,1,6,1,-6,-1,-1,6,6]
private theorem k895_12 : ClosedSkeleton12 w895_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket895 : List (List Int) := [w895_0,w895_1,w895_2,w895_3,w895_4,w895_5,w895_6,w895_7,w895_8,w895_9,w895_10,w895_11,w895_12]
private theorem cov895 : dfaShardWords suffix895 6 = bucket895 := by decide +kernel
theorem close895 (v : List Int) (hv : v ∈ dfaShardWords suffix895 6) : ClosedSkeleton12 v := by
  rw [cov895] at hv
  simp only [bucket895,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k895_0
  · exact hv.symm ▸ k895_1
  · exact hv.symm ▸ k895_2
  · exact hv.symm ▸ k895_3
  · exact hv.symm ▸ k895_4
  · exact hv.symm ▸ k895_5
  · exact hv.symm ▸ k895_6
  · exact hv.symm ▸ k895_7
  · exact hv.symm ▸ k895_8
  · exact hv.symm ▸ k895_9
  · exact hv.symm ▸ k895_10
  · exact hv.symm ▸ k895_11
  · exact hv.symm ▸ k895_12
#print axioms close895
end AK3.Cost13.Batch
