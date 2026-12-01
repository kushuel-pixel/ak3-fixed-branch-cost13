import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix341 : List Int := [-6,-6,-6,-1,-6,1]
private def w341_0 : List Int := [-1,-1,-6,-6,-1,-1,-6,-6,-6,-1,-6,1]
private theorem k341_0 : ClosedSkeleton12 w341_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_1 : List Int := [-6,1,-6,-1,-6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_1 : ClosedSkeleton12 w341_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_2 : List Int := [6,1,-6,1,-6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_2 : ClosedSkeleton12 w341_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_3 : List Int := [-6,-1,-6,-1,6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_3 : ClosedSkeleton12 w341_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_4 : List Int := [-1,6,1,1,6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_4 : ClosedSkeleton12 w341_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_5 : List Int := [1,-6,-1,-1,-6,1,-6,-6,-6,-1,-6,1]
private theorem k341_5 : ClosedSkeleton12 w341_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_6 : List Int := [1,-6,1,1,-6,1,-6,-6,-6,-1,-6,1]
private theorem k341_6 : ClosedSkeleton12 w341_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_7 : List Int := [-6,-1,6,-1,6,1,-6,-6,-6,-1,-6,1]
private theorem k341_7 : ClosedSkeleton12 w341_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_8 : List Int := [1,6,6,6,6,1,-6,-6,-6,-1,-6,1]
private theorem k341_8 : ClosedSkeleton12 w341_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_9 : List Int := [-1,6,-1,-6,-1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_9 : ClosedSkeleton12 w341_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_10 : List Int := [1,6,-1,6,-1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_10 : ClosedSkeleton12 w341_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w341_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w341_10 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w341_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_10 28 (by decide +kernel))
private def w341_11 : List Int := [-1,-6,-1,-6,1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_11 : ClosedSkeleton12 w341_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_12 : List Int := [-6,1,6,6,1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_12 : ClosedSkeleton12 w341_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_13 : List Int := [-6,-6,-1,-1,-6,-6,-6,-6,-6,-1,-6,1]
private theorem k341_13 : ClosedSkeleton12 w341_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w341_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w341_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w341_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_13 28 (by decide +kernel))
def bucket341 : List (List Int) := [w341_0,w341_1,w341_2,w341_3,w341_4,w341_5,w341_6,w341_7,w341_8,w341_9,w341_10,w341_11,w341_12,w341_13]
private theorem cov341 : dfaShardWords suffix341 6 = bucket341 := by decide +kernel
theorem close341 (v : List Int) (hv : v ∈ dfaShardWords suffix341 6) : ClosedSkeleton12 v := by
  rw [cov341] at hv
  simp only [bucket341,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k341_0
  · exact hv.symm ▸ k341_1
  · exact hv.symm ▸ k341_2
  · exact hv.symm ▸ k341_3
  · exact hv.symm ▸ k341_4
  · exact hv.symm ▸ k341_5
  · exact hv.symm ▸ k341_6
  · exact hv.symm ▸ k341_7
  · exact hv.symm ▸ k341_8
  · exact hv.symm ▸ k341_9
  · exact hv.symm ▸ k341_10
  · exact hv.symm ▸ k341_11
  · exact hv.symm ▸ k341_12
  · exact hv.symm ▸ k341_13
#print axioms close341
end AK3.Cost13.Batch
