import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix49 : List Int := [-6,1,-6,-6,-1,-1]
private def w49_0 : List Int := [-1,-6,1,6,-1,-1,-6,1,-6,-6,-1,-1]
private theorem k49_0 : ClosedSkeleton12 w49_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_1 : List Int := [-6,1,1,-6,-6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_1 : ClosedSkeleton12 w49_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_2 : List Int := [1,1,-6,-6,-6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_2 : ClosedSkeleton12 w49_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_3 : List Int := [6,6,1,1,6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_3 : ClosedSkeleton12 w49_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_4 : List Int := [1,1,6,6,6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_4 : ClosedSkeleton12 w49_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_5 : List Int := [-6,-1,-6,-6,1,1,-6,1,-6,-6,-1,-1]
private theorem k49_5 : ClosedSkeleton12 w49_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w49_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w49_6 : List Int := [-1,6,6,1,6,1,-6,1,-6,-6,-1,-1]
private theorem k49_6 : ClosedSkeleton12 w49_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_6 28 (by decide +kernel))
private def w49_7 : List Int := [1,6,-1,-1,-1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_7 : ClosedSkeleton12 w49_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_8 : List Int := [-6,-6,1,6,-1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_8 : ClosedSkeleton12 w49_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_8 28 (by decide +kernel))
private def w49_9 : List Int := [1,6,1,1,1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_9 : ClosedSkeleton12 w49_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 28 (by decide +kernel))
private def w49_10 : List Int := [6,1,6,1,1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_10 : ClosedSkeleton12 w49_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,1,-6,-6,-1,-1]
private theorem k49_11 : ClosedSkeleton12 w49_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 28 (by decide +kernel))
private def w49_12 : List Int := [-1,-1,-6,1,-6,-6,-6,1,-6,-6,-1,-1]
private theorem k49_12 : ClosedSkeleton12 w49_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket49 : List (List Int) := [w49_0,w49_1,w49_2,w49_3,w49_4,w49_5,w49_6,w49_7,w49_8,w49_9,w49_10,w49_11,w49_12]
private theorem cov49 : dfaShardWords suffix49 6 = bucket49 := by decide +kernel
theorem close49 (v : List Int) (hv : v ∈ dfaShardWords suffix49 6) : ClosedSkeleton12 v := by
  rw [cov49] at hv
  simp only [bucket49,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k49_0
  · exact hv.symm ▸ k49_1
  · exact hv.symm ▸ k49_2
  · exact hv.symm ▸ k49_3
  · exact hv.symm ▸ k49_4
  · exact hv.symm ▸ k49_5
  · exact hv.symm ▸ k49_6
  · exact hv.symm ▸ k49_7
  · exact hv.symm ▸ k49_8
  · exact hv.symm ▸ k49_9
  · exact hv.symm ▸ k49_10
  · exact hv.symm ▸ k49_11
  · exact hv.symm ▸ k49_12
#print axioms close49
end AK3.Cost13.Batch
