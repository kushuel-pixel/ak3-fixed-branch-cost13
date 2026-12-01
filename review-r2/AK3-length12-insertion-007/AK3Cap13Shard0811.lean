import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix811 : List Int := [-6,1,1,1,1,6]
private def w811_0 : List Int := [-6,1,6,-1,-1,-1,-6,1,1,1,1,6]
private theorem k811_0 : ClosedSkeleton12 w811_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_1 : List Int := [6,6,1,6,-1,-1,-6,1,1,1,1,6]
private theorem k811_1 : ClosedSkeleton12 w811_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_2 : List Int := [-1,-6,-1,-6,-6,-1,-6,1,1,1,1,6]
private theorem k811_2 : ClosedSkeleton12 w811_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w811_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_2 28 (by decide +kernel))
private def w811_3 : List Int := [1,1,-6,-1,6,-1,-6,1,1,1,1,6]
private theorem k811_3 : ClosedSkeleton12 w811_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_4 : List Int := [-6,1,6,1,1,1,-6,1,1,1,1,6]
private theorem k811_4 : ClosedSkeleton12 w811_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_5 : List Int := [6,6,1,6,1,1,-6,1,1,1,1,6]
private theorem k811_5 : ClosedSkeleton12 w811_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_6 : List Int := [-1,-6,-1,-6,-6,1,-6,1,1,1,1,6]
private theorem k811_6 : ClosedSkeleton12 w811_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_6 28 (by decide +kernel))
private def w811_7 : List Int := [1,1,-6,-1,6,1,-6,1,1,1,1,6]
private theorem k811_7 : ClosedSkeleton12 w811_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_8 : List Int := [6,-1,-1,-6,-1,-6,-6,1,1,1,1,6]
private theorem k811_8 : ClosedSkeleton12 w811_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_9 : List Int := [-1,-6,1,1,-6,-6,-6,1,1,1,1,6]
private theorem k811_9 : ClosedSkeleton12 w811_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket811 : List (List Int) := [w811_0,w811_1,w811_2,w811_3,w811_4,w811_5,w811_6,w811_7,w811_8,w811_9]
private theorem cov811 : dfaShardWords suffix811 6 = bucket811 := by decide +kernel
theorem close811 (v : List Int) (hv : v ∈ dfaShardWords suffix811 6) : ClosedSkeleton12 v := by
  rw [cov811] at hv
  simp only [bucket811,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k811_0
  · exact hv.symm ▸ k811_1
  · exact hv.symm ▸ k811_2
  · exact hv.symm ▸ k811_3
  · exact hv.symm ▸ k811_4
  · exact hv.symm ▸ k811_5
  · exact hv.symm ▸ k811_6
  · exact hv.symm ▸ k811_7
  · exact hv.symm ▸ k811_8
  · exact hv.symm ▸ k811_9
#print axioms close811
end AK3.Cost13.Batch
