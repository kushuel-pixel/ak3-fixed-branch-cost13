import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix658 : List Int := [-6,-1,-6,-1,-6,-6]
private def w658_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_0 : ClosedSkeleton12 w658_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_1 : List Int := [-6,1,-6,1,-6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_1 : ClosedSkeleton12 w658_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_2 : ClosedSkeleton12 w658_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w658_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_2 28 (by decide +kernel))
private def w658_3 : List Int := [6,-1,-6,-1,6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_3 : ClosedSkeleton12 w658_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_4 : List Int := [6,-1,6,-1,6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_4 : ClosedSkeleton12 w658_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_5 : List Int := [1,-6,-6,1,1,1,-6,-1,-6,-1,-6,-6]
private theorem k658_5 : ClosedSkeleton12 w658_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_6 : List Int := [6,-1,-1,6,1,1,-6,-1,-6,-1,-6,-6]
private theorem k658_6 : ClosedSkeleton12 w658_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_7 : List Int := [-6,1,-6,-1,-6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_7 : ClosedSkeleton12 w658_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_8 : List Int := [6,1,-6,1,-6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_8 : ClosedSkeleton12 w658_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w658_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w658_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w658_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_8 28 (by decide +kernel))
private def w658_9 : List Int := [-6,-1,-6,-1,6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_9 : ClosedSkeleton12 w658_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_10 : List Int := [-1,6,1,1,6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_10 : ClosedSkeleton12 w658_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-1,-6,-1,-6,-6]
private theorem k658_11 : ClosedSkeleton12 w658_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_11 28 (by decide +kernel))
private def w658_12 : List Int := [-1,-1,-6,1,1,-6,-6,-1,-6,-1,-6,-6]
private theorem k658_12 : ClosedSkeleton12 w658_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_13 : List Int := [1,1,1,1,-6,-6,-6,-1,-6,-1,-6,-6]
private theorem k658_13 : ClosedSkeleton12 w658_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket658 : List (List Int) := [w658_0,w658_1,w658_2,w658_3,w658_4,w658_5,w658_6,w658_7,w658_8,w658_9,w658_10,w658_11,w658_12,w658_13]
private theorem cov658 : dfaShardWords suffix658 6 = bucket658 := by decide +kernel
theorem close658 (v : List Int) (hv : v ∈ dfaShardWords suffix658 6) : ClosedSkeleton12 v := by
  rw [cov658] at hv
  simp only [bucket658,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k658_0
  · exact hv.symm ▸ k658_1
  · exact hv.symm ▸ k658_2
  · exact hv.symm ▸ k658_3
  · exact hv.symm ▸ k658_4
  · exact hv.symm ▸ k658_5
  · exact hv.symm ▸ k658_6
  · exact hv.symm ▸ k658_7
  · exact hv.symm ▸ k658_8
  · exact hv.symm ▸ k658_9
  · exact hv.symm ▸ k658_10
  · exact hv.symm ▸ k658_11
  · exact hv.symm ▸ k658_12
  · exact hv.symm ▸ k658_13
#print axioms close658
end AK3.Cost13.Batch
