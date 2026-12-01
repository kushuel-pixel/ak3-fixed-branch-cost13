import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix363 : List Int := [1,1,-6,1,-6,1]
private def w363_0 : List Int := [6,-1,-1,-6,1,1,1,1,-6,1,-6,1]
private theorem k363_0 : ClosedSkeleton12 w363_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_0 28 (by decide +kernel))
private def w363_1 : List Int := [-6,-1,-6,-1,-6,1,1,1,-6,1,-6,1]
private theorem k363_1 : ClosedSkeleton12 w363_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_1 28 (by decide +kernel))
private def w363_2 : List Int := [-1,6,1,1,-6,1,1,1,-6,1,-6,1]
private theorem k363_2 : ClosedSkeleton12 w363_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_3 : List Int := [1,6,1,1,6,1,1,1,-6,1,-6,1]
private theorem k363_3 : ClosedSkeleton12 w363_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w363_3 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w363_3 28 (by decide +kernel))
private def w363_4 : List Int := [6,1,6,1,6,1,1,1,-6,1,-6,1]
private theorem k363_4 : ClosedSkeleton12 w363_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_5 : List Int := [-6,1,1,1,1,-6,1,1,-6,1,-6,1]
private theorem k363_5 : ClosedSkeleton12 w363_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_5 28 (by decide +kernel))
private def w363_6 : List Int := [1,1,-6,1,1,-6,1,1,-6,1,-6,1]
private theorem k363_6 : ClosedSkeleton12 w363_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_7 : List Int := [-6,1,-6,-6,-1,6,1,1,-6,1,-6,1]
private theorem k363_7 : ClosedSkeleton12 w363_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_8 : List Int := [-1,-6,-1,6,-1,6,1,1,-6,1,-6,1]
private theorem k363_8 : ClosedSkeleton12 w363_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_9 : List Int := [-6,1,-6,-6,1,6,1,1,-6,1,-6,1]
private theorem k363_9 : ClosedSkeleton12 w363_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_9 28 (by decide +kernel))
private def w363_10 : List Int := [-1,-6,-1,6,1,6,1,1,-6,1,-6,1]
private theorem k363_10 : ClosedSkeleton12 w363_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_11 : List Int := [6,6,-1,-1,6,6,1,1,-6,1,-6,1]
private theorem k363_11 : ClosedSkeleton12 w363_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_12 : List Int := [-1,6,6,-1,6,6,1,1,-6,1,-6,1]
private theorem k363_12 : ClosedSkeleton12 w363_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket363 : List (List Int) := [w363_0,w363_1,w363_2,w363_3,w363_4,w363_5,w363_6,w363_7,w363_8,w363_9,w363_10,w363_11,w363_12]
private theorem cov363 : dfaShardWords suffix363 6 = bucket363 := by decide +kernel
theorem close363 (v : List Int) (hv : v ∈ dfaShardWords suffix363 6) : ClosedSkeleton12 v := by
  rw [cov363] at hv
  simp only [bucket363,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k363_0
  · exact hv.symm ▸ k363_1
  · exact hv.symm ▸ k363_2
  · exact hv.symm ▸ k363_3
  · exact hv.symm ▸ k363_4
  · exact hv.symm ▸ k363_5
  · exact hv.symm ▸ k363_6
  · exact hv.symm ▸ k363_7
  · exact hv.symm ▸ k363_8
  · exact hv.symm ▸ k363_9
  · exact hv.symm ▸ k363_10
  · exact hv.symm ▸ k363_11
  · exact hv.symm ▸ k363_12
#print axioms close363
end AK3.Cost13.Batch
