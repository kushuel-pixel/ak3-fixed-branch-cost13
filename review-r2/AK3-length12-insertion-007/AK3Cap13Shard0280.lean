import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix280 : List Int := [-6,1,1,-6,1,1]
private def w280_0 : List Int := [6,1,6,-1,-1,-1,-6,1,1,-6,1,1]
private theorem k280_0 : ClosedSkeleton12 w280_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_1 : List Int := [-1,6,-1,-6,-6,-1,-6,1,1,-6,1,1]
private theorem k280_1 : ClosedSkeleton12 w280_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_2 : List Int := [1,1,6,-1,6,-1,-6,1,1,-6,1,1]
private theorem k280_2 : ClosedSkeleton12 w280_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w280_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w280_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w280_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_2 28 (by decide +kernel))
private def w280_3 : List Int := [1,6,1,1,1,1,-6,1,1,-6,1,1]
private theorem k280_3 : ClosedSkeleton12 w280_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_4 : List Int := [6,1,6,1,1,1,-6,1,1,-6,1,1]
private theorem k280_4 : ClosedSkeleton12 w280_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_5 : List Int := [-1,-1,-6,-1,-6,1,-6,1,1,-6,1,1]
private theorem k280_5 : ClosedSkeleton12 w280_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_6 : List Int := [-1,-1,-6,1,-6,1,-6,1,1,-6,1,1]
private theorem k280_6 : ClosedSkeleton12 w280_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 28 (by decide +kernel))
private def w280_7 : List Int := [-6,-6,-6,1,6,1,-6,1,1,-6,1,1]
private theorem k280_7 : ClosedSkeleton12 w280_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_8 : List Int := [6,6,6,1,6,1,-6,1,1,-6,1,1]
private theorem k280_8 : ClosedSkeleton12 w280_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w280_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_8 28 (by decide +kernel))
private def w280_9 : List Int := [1,-6,-1,6,6,1,-6,1,1,-6,1,1]
private theorem k280_9 : ClosedSkeleton12 w280_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 28 (by decide +kernel))
private def w280_10 : List Int := [1,-6,1,6,6,1,-6,1,1,-6,1,1]
private theorem k280_10 : ClosedSkeleton12 w280_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w280_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_10 28 (by decide +kernel))
private def w280_11 : List Int := [-6,-1,-1,-6,1,-6,-6,1,1,-6,1,1]
private theorem k280_11 : ClosedSkeleton12 w280_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_12 : List Int := [6,-1,-6,-1,-6,-6,-6,1,1,-6,1,1]
private theorem k280_12 : ClosedSkeleton12 w280_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_13 : List Int := [6,-1,6,-1,-6,-6,-6,1,1,-6,1,1]
private theorem k280_13 : ClosedSkeleton12 w280_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket280 : List (List Int) := [w280_0,w280_1,w280_2,w280_3,w280_4,w280_5,w280_6,w280_7,w280_8,w280_9,w280_10,w280_11,w280_12,w280_13]
private theorem cov280 : dfaShardWords suffix280 6 = bucket280 := by decide +kernel
theorem close280 (v : List Int) (hv : v ∈ dfaShardWords suffix280 6) : ClosedSkeleton12 v := by
  rw [cov280] at hv
  simp only [bucket280,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k280_0
  · exact hv.symm ▸ k280_1
  · exact hv.symm ▸ k280_2
  · exact hv.symm ▸ k280_3
  · exact hv.symm ▸ k280_4
  · exact hv.symm ▸ k280_5
  · exact hv.symm ▸ k280_6
  · exact hv.symm ▸ k280_7
  · exact hv.symm ▸ k280_8
  · exact hv.symm ▸ k280_9
  · exact hv.symm ▸ k280_10
  · exact hv.symm ▸ k280_11
  · exact hv.symm ▸ k280_12
  · exact hv.symm ▸ k280_13
#print axioms close280
end AK3.Cost13.Batch
