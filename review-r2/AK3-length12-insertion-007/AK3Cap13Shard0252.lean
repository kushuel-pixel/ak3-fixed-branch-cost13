import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix252 : List Int := [-1,-1,-6,1,1,1]
private def w252_0 : List Int := [-1,6,1,-6,-1,-1,-1,-1,-6,1,1,1]
private theorem k252_0 : ClosedSkeleton12 w252_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w252_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_0 28 (by decide +kernel))
private def w252_1 : List Int := [-1,6,1,6,-1,-1,-1,-1,-6,1,1,1]
private theorem k252_1 : ClosedSkeleton12 w252_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_2 : List Int := [6,6,1,1,-6,-1,-1,-1,-6,1,1,1]
private theorem k252_2 : ClosedSkeleton12 w252_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w252_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_2 28 (by decide +kernel))
private def w252_3 : List Int := [-1,-1,-1,-1,6,-1,-1,-1,-6,1,1,1]
private theorem k252_3 : ClosedSkeleton12 w252_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_4 : List Int := [-6,1,1,6,6,-1,-1,-1,-6,1,1,1]
private theorem k252_4 : ClosedSkeleton12 w252_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_5 : List Int := [6,1,6,-1,-1,-6,-1,-1,-6,1,1,1]
private theorem k252_5 : ClosedSkeleton12 w252_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_6 : List Int := [-6,-6,1,6,1,-6,-1,-1,-6,1,1,1]
private theorem k252_6 : ClosedSkeleton12 w252_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_7 : List Int := [-1,6,-1,-6,-6,-6,-1,-1,-6,1,1,1]
private theorem k252_7 : ClosedSkeleton12 w252_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_8 : List Int := [6,1,-6,-1,-1,6,-1,-1,-6,1,1,1]
private theorem k252_8 : ClosedSkeleton12 w252_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_9 : List Int := [6,6,1,-6,-1,6,-1,-1,-6,1,1,1]
private theorem k252_9 : ClosedSkeleton12 w252_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w252_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_9 28 (by decide +kernel))
private def w252_10 : List Int := [-6,1,-6,1,1,6,-1,-1,-6,1,1,1]
private theorem k252_10 : ClosedSkeleton12 w252_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_11 : List Int := [-6,-6,1,-6,1,6,-1,-1,-6,1,1,1]
private theorem k252_11 : ClosedSkeleton12 w252_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_12 : List Int := [-1,-1,6,-1,6,6,-1,-1,-6,1,1,1]
private theorem k252_12 : ClosedSkeleton12 w252_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_13 : List Int := [-1,6,-1,6,6,6,-1,-1,-6,1,1,1]
private theorem k252_13 : ClosedSkeleton12 w252_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w252_13 28 gates3 roots3) links3 (by decide +kernel)))
def bucket252 : List (List Int) := [w252_0,w252_1,w252_2,w252_3,w252_4,w252_5,w252_6,w252_7,w252_8,w252_9,w252_10,w252_11,w252_12,w252_13]
private theorem cov252 : dfaShardWords suffix252 6 = bucket252 := by decide +kernel
theorem close252 (v : List Int) (hv : v ∈ dfaShardWords suffix252 6) : ClosedSkeleton12 v := by
  rw [cov252] at hv
  simp only [bucket252,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k252_0
  · exact hv.symm ▸ k252_1
  · exact hv.symm ▸ k252_2
  · exact hv.symm ▸ k252_3
  · exact hv.symm ▸ k252_4
  · exact hv.symm ▸ k252_5
  · exact hv.symm ▸ k252_6
  · exact hv.symm ▸ k252_7
  · exact hv.symm ▸ k252_8
  · exact hv.symm ▸ k252_9
  · exact hv.symm ▸ k252_10
  · exact hv.symm ▸ k252_11
  · exact hv.symm ▸ k252_12
  · exact hv.symm ▸ k252_13
#print axioms close252
end AK3.Cost13.Batch
