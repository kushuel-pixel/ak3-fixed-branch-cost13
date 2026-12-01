import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix211 : List Int := [-6,1,6,1,6,-1]
private def w211_0 : List Int := [1,6,-1,-1,-1,-1,-6,1,6,1,6,-1]
private theorem k211_0 : ClosedSkeleton12 w211_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w211_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 28 (by decide +kernel))
private def w211_1 : List Int := [-6,-6,1,6,-1,-1,-6,1,6,1,6,-1]
private theorem k211_1 : ClosedSkeleton12 w211_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,1,6,1,6,-1]
private theorem k211_2 : ClosedSkeleton12 w211_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_3 : List Int := [-1,-1,-6,1,-6,-1,-6,1,6,1,6,-1]
private theorem k211_3 : ClosedSkeleton12 w211_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w211_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_3 28 (by decide +kernel))
private def w211_4 : List Int := [-6,-6,-6,1,6,-1,-6,1,6,1,6,-1]
private theorem k211_4 : ClosedSkeleton12 w211_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_5 : List Int := [6,6,6,1,6,-1,-6,1,6,1,6,-1]
private theorem k211_5 : ClosedSkeleton12 w211_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_6 : List Int := [1,-6,-1,6,6,-1,-6,1,6,1,6,-1]
private theorem k211_6 : ClosedSkeleton12 w211_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_7 : List Int := [1,-6,1,6,6,-1,-6,1,6,1,6,-1]
private theorem k211_7 : ClosedSkeleton12 w211_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w211_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 28 (by decide +kernel))
private def w211_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,1,6,1,6,-1]
private theorem k211_8 : ClosedSkeleton12 w211_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w211_8 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 28 (by decide +kernel))
private def w211_9 : List Int := [6,-1,-1,-6,1,-6,-6,1,6,1,6,-1]
private theorem k211_9 : ClosedSkeleton12 w211_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,1,6,1,6,-1]
private theorem k211_10 : ClosedSkeleton12 w211_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_10 28 (by decide +kernel))
private def w211_11 : List Int := [-1,6,1,1,-6,-6,-6,1,6,1,6,-1]
private theorem k211_11 : ClosedSkeleton12 w211_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket211 : List (List Int) := [w211_0,w211_1,w211_2,w211_3,w211_4,w211_5,w211_6,w211_7,w211_8,w211_9,w211_10,w211_11]
private theorem cov211 : dfaShardWords suffix211 6 = bucket211 := by decide +kernel
theorem close211 (v : List Int) (hv : v ∈ dfaShardWords suffix211 6) : ClosedSkeleton12 v := by
  rw [cov211] at hv
  simp only [bucket211,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k211_0
  · exact hv.symm ▸ k211_1
  · exact hv.symm ▸ k211_2
  · exact hv.symm ▸ k211_3
  · exact hv.symm ▸ k211_4
  · exact hv.symm ▸ k211_5
  · exact hv.symm ▸ k211_6
  · exact hv.symm ▸ k211_7
  · exact hv.symm ▸ k211_8
  · exact hv.symm ▸ k211_9
  · exact hv.symm ▸ k211_10
  · exact hv.symm ▸ k211_11
#print axioms close211
end AK3.Cost13.Batch
