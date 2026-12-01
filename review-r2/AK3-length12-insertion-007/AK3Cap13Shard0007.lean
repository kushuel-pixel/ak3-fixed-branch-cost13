import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix7 : List Int := [1,6,-1,-1,-1,-1]
private def w7_0 : List Int := [-1,6,6,1,1,1,1,6,-1,-1,-1,-1]
private theorem k7_0 : ClosedSkeleton12 w7_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_1 : List Int := [-6,-6,-6,-6,1,1,1,6,-1,-1,-1,-1]
private theorem k7_1 : ClosedSkeleton12 w7_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_2 : List Int := [-6,1,6,-1,-6,1,1,6,-1,-1,-1,-1]
private theorem k7_2 : ClosedSkeleton12 w7_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_3 : List Int := [-6,1,6,1,-6,1,1,6,-1,-1,-1,-1]
private theorem k7_3 : ClosedSkeleton12 w7_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_4 : List Int := [6,1,-6,-1,6,1,1,6,-1,-1,-1,-1]
private theorem k7_4 : ClosedSkeleton12 w7_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_5 : List Int := [-1,-6,1,6,-1,-6,1,6,-1,-1,-1,-1]
private theorem k7_5 : ClosedSkeleton12 w7_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_6 : List Int := [-6,-6,-6,1,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_6 : ClosedSkeleton12 w7_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w7_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w7_6 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w7_6 28 (by decide +kernel))
private def w7_7 : List Int := [6,6,6,1,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_7 : ClosedSkeleton12 w7_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_8 : List Int := [1,-6,-1,6,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_8 : ClosedSkeleton12 w7_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_9 : List Int := [1,-6,1,6,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_9 : ClosedSkeleton12 w7_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_10 : List Int := [-6,1,1,-6,-6,-6,1,6,-1,-1,-1,-1]
private theorem k7_10 : ClosedSkeleton12 w7_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_11 : List Int := [1,1,-6,-6,-6,-6,1,6,-1,-1,-1,-1]
private theorem k7_11 : ClosedSkeleton12 w7_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_12 : List Int := [-1,6,1,-6,-1,6,1,6,-1,-1,-1,-1]
private theorem k7_12 : ClosedSkeleton12 w7_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_13 : List Int := [-1,6,1,6,-1,6,1,6,-1,-1,-1,-1]
private theorem k7_13 : ClosedSkeleton12 w7_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_14 : List Int := [1,6,-1,-6,1,6,1,6,-1,-1,-1,-1]
private theorem k7_14 : ClosedSkeleton12 w7_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_15 : List Int := [-1,-1,-1,-1,6,6,1,6,-1,-1,-1,-1]
private theorem k7_15 : ClosedSkeleton12 w7_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_16 : List Int := [-6,1,1,6,6,6,1,6,-1,-1,-1,-1]
private theorem k7_16 : ClosedSkeleton12 w7_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w7_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 28 (by decide +kernel))
def bucket7 : List (List Int) := [w7_0,w7_1,w7_2,w7_3,w7_4,w7_5,w7_6,w7_7,w7_8,w7_9,w7_10,w7_11,w7_12,w7_13,w7_14,w7_15,w7_16]
private theorem cov7 : dfaShardWords suffix7 6 = bucket7 := by decide +kernel
theorem close7 (v : List Int) (hv : v ∈ dfaShardWords suffix7 6) : ClosedSkeleton12 v := by
  rw [cov7] at hv
  simp only [bucket7,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k7_0
  · exact hv.symm ▸ k7_1
  · exact hv.symm ▸ k7_2
  · exact hv.symm ▸ k7_3
  · exact hv.symm ▸ k7_4
  · exact hv.symm ▸ k7_5
  · exact hv.symm ▸ k7_6
  · exact hv.symm ▸ k7_7
  · exact hv.symm ▸ k7_8
  · exact hv.symm ▸ k7_9
  · exact hv.symm ▸ k7_10
  · exact hv.symm ▸ k7_11
  · exact hv.symm ▸ k7_12
  · exact hv.symm ▸ k7_13
  · exact hv.symm ▸ k7_14
  · exact hv.symm ▸ k7_15
  · exact hv.symm ▸ k7_16
#print axioms close7
end AK3.Cost13.Batch
