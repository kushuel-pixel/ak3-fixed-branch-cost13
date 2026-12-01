import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix170 : List Int := [6,6,-1,-1,6,-1]
private def w170_0 : List Int := [1,-6,-1,6,-1,-1,6,6,-1,-1,6,-1]
private theorem k170_0 : ClosedSkeleton12 w170_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_1 : List Int := [1,-6,1,6,-1,-1,6,6,-1,-1,6,-1]
private theorem k170_1 : ClosedSkeleton12 w170_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_1 28 (by decide +kernel))
private def w170_2 : List Int := [-1,6,6,1,6,-1,6,6,-1,-1,6,-1]
private theorem k170_2 : ClosedSkeleton12 w170_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_3 : List Int := [-1,-6,1,6,1,1,6,6,-1,-1,6,-1]
private theorem k170_3 : ClosedSkeleton12 w170_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_4 : List Int := [-1,-1,-6,-6,-6,1,6,6,-1,-1,6,-1]
private theorem k170_4 : ClosedSkeleton12 w170_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_5 : List Int := [1,6,6,-1,6,1,6,6,-1,-1,6,-1]
private theorem k170_5 : ClosedSkeleton12 w170_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_5 28 (by decide +kernel))
private def w170_6 : List Int := [1,6,6,1,6,1,6,6,-1,-1,6,-1]
private theorem k170_6 : ClosedSkeleton12 w170_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_7 : List Int := [-1,-1,6,6,6,1,6,6,-1,-1,6,-1]
private theorem k170_7 : ClosedSkeleton12 w170_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_8 : List Int := [-1,-6,-1,-1,-1,6,6,6,-1,-1,6,-1]
private theorem k170_8 : ClosedSkeleton12 w170_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_9 : List Int := [-1,-1,-1,-6,-1,6,6,6,-1,-1,6,-1]
private theorem k170_9 : ClosedSkeleton12 w170_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w170_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w170_9 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_9 28 (by decide +kernel))
private def w170_10 : List Int := [1,1,1,-6,-1,6,6,6,-1,-1,6,-1]
private theorem k170_10 : ClosedSkeleton12 w170_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_11 : List Int := [-1,-6,1,1,1,6,6,6,-1,-1,6,-1]
private theorem k170_11 : ClosedSkeleton12 w170_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_12 : List Int := [-6,-1,6,6,6,6,6,6,-1,-1,6,-1]
private theorem k170_12 : ClosedSkeleton12 w170_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket170 : List (List Int) := [w170_0,w170_1,w170_2,w170_3,w170_4,w170_5,w170_6,w170_7,w170_8,w170_9,w170_10,w170_11,w170_12]
private theorem cov170 : dfaShardWords suffix170 6 = bucket170 := by decide +kernel
theorem close170 (v : List Int) (hv : v ∈ dfaShardWords suffix170 6) : ClosedSkeleton12 v := by
  rw [cov170] at hv
  simp only [bucket170,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k170_0
  · exact hv.symm ▸ k170_1
  · exact hv.symm ▸ k170_2
  · exact hv.symm ▸ k170_3
  · exact hv.symm ▸ k170_4
  · exact hv.symm ▸ k170_5
  · exact hv.symm ▸ k170_6
  · exact hv.symm ▸ k170_7
  · exact hv.symm ▸ k170_8
  · exact hv.symm ▸ k170_9
  · exact hv.symm ▸ k170_10
  · exact hv.symm ▸ k170_11
  · exact hv.symm ▸ k170_12
#print axioms close170
end AK3.Cost13.Batch
