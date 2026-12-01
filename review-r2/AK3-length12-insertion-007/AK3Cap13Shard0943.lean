import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix943 : List Int := [1,6,6,1,6,6]
private def w943_0 : List Int := [1,6,1,1,1,1,1,6,6,1,6,6]
private theorem k943_0 : ClosedSkeleton12 w943_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_1 : List Int := [6,1,6,1,1,1,1,6,6,1,6,6]
private theorem k943_1 : ClosedSkeleton12 w943_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 28 (by decide +kernel))
private def w943_2 : List Int := [-1,-1,-6,-1,-6,1,1,6,6,1,6,6]
private theorem k943_2 : ClosedSkeleton12 w943_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_3 : List Int := [-1,-1,-6,1,-6,1,1,6,6,1,6,6]
private theorem k943_3 : ClosedSkeleton12 w943_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_4 : List Int := [-6,-6,-6,1,6,1,1,6,6,1,6,6]
private theorem k943_4 : ClosedSkeleton12 w943_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w943_4 28 gates3 roots3) links3 (by decide +kernel)))
private def w943_5 : List Int := [6,6,6,1,6,1,1,6,6,1,6,6]
private theorem k943_5 : ClosedSkeleton12 w943_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_6 : List Int := [1,-6,-1,6,6,1,1,6,6,1,6,6]
private theorem k943_6 : ClosedSkeleton12 w943_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w943_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_6 28 (by decide +kernel))
private def w943_7 : List Int := [1,-6,1,6,6,1,1,6,6,1,6,6]
private theorem k943_7 : ClosedSkeleton12 w943_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_8 : List Int := [-6,-1,-1,-6,1,-6,1,6,6,1,6,6]
private theorem k943_8 : ClosedSkeleton12 w943_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_9 : List Int := [6,-1,-6,-1,-6,-6,1,6,6,1,6,6]
private theorem k943_9 : ClosedSkeleton12 w943_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_10 : List Int := [6,-1,6,-1,-6,-6,1,6,6,1,6,6]
private theorem k943_10 : ClosedSkeleton12 w943_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_11 : List Int := [6,1,1,-6,-1,6,1,6,6,1,6,6]
private theorem k943_11 : ClosedSkeleton12 w943_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_11 28 (by decide +kernel))
private def w943_12 : List Int := [6,1,1,6,-1,6,1,6,6,1,6,6]
private theorem k943_12 : ClosedSkeleton12 w943_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_13 : List Int := [6,6,6,6,1,6,1,6,6,1,6,6]
private theorem k943_13 : ClosedSkeleton12 w943_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_14 : List Int := [-6,1,-6,1,6,6,1,6,6,1,6,6]
private theorem k943_14 : ClosedSkeleton12 w943_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket943 : List (List Int) := [w943_0,w943_1,w943_2,w943_3,w943_4,w943_5,w943_6,w943_7,w943_8,w943_9,w943_10,w943_11,w943_12,w943_13,w943_14]
private theorem cov943 : dfaShardWords suffix943 6 = bucket943 := by decide +kernel
theorem close943 (v : List Int) (hv : v ∈ dfaShardWords suffix943 6) : ClosedSkeleton12 v := by
  rw [cov943] at hv
  simp only [bucket943,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k943_0
  · exact hv.symm ▸ k943_1
  · exact hv.symm ▸ k943_2
  · exact hv.symm ▸ k943_3
  · exact hv.symm ▸ k943_4
  · exact hv.symm ▸ k943_5
  · exact hv.symm ▸ k943_6
  · exact hv.symm ▸ k943_7
  · exact hv.symm ▸ k943_8
  · exact hv.symm ▸ k943_9
  · exact hv.symm ▸ k943_10
  · exact hv.symm ▸ k943_11
  · exact hv.symm ▸ k943_12
  · exact hv.symm ▸ k943_13
  · exact hv.symm ▸ k943_14
#print axioms close943
end AK3.Cost13.Batch
