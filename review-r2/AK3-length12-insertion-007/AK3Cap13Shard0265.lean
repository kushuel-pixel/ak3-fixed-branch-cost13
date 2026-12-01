import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix265 : List Int := [-6,1,6,1,1,1]
private def w265_0 : List Int := [-6,-1,-1,6,-1,-1,-6,1,6,1,1,1]
private theorem k265_0 : ClosedSkeleton12 w265_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_1 : List Int := [6,1,-6,-1,-6,-1,-6,1,6,1,1,1]
private theorem k265_1 : ClosedSkeleton12 w265_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_2 : List Int := [6,6,1,-6,-6,-1,-6,1,6,1,1,1]
private theorem k265_2 : ClosedSkeleton12 w265_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w265_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 28 (by decide +kernel))
private def w265_3 : List Int := [-1,-6,1,1,6,-1,-6,1,6,1,1,1]
private theorem k265_3 : ClosedSkeleton12 w265_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_4 : List Int := [-6,-1,-1,6,1,1,-6,1,6,1,1,1]
private theorem k265_4 : ClosedSkeleton12 w265_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_5 : List Int := [6,1,-6,-1,-6,1,-6,1,6,1,1,1]
private theorem k265_5 : ClosedSkeleton12 w265_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_6 : List Int := [6,6,1,-6,-6,1,-6,1,6,1,1,1]
private theorem k265_6 : ClosedSkeleton12 w265_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_7 : List Int := [-1,-6,1,1,6,1,-6,1,6,1,1,1]
private theorem k265_7 : ClosedSkeleton12 w265_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_8 : List Int := [1,6,1,6,-1,-6,-6,1,6,1,1,1]
private theorem k265_8 : ClosedSkeleton12 w265_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_9 : List Int := [6,1,6,6,-1,-6,-6,1,6,1,1,1]
private theorem k265_9 : ClosedSkeleton12 w265_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w265_9 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w265_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w265_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w265_9 28 (by decide +kernel))
private def w265_10 : List Int := [-1,6,-1,-6,1,-6,-6,1,6,1,1,1]
private theorem k265_10 : ClosedSkeleton12 w265_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_11 : List Int := [1,6,-1,6,1,-6,-6,1,6,1,1,1]
private theorem k265_11 : ClosedSkeleton12 w265_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_12 : List Int := [6,6,-1,-1,-6,-6,-6,1,6,1,1,1]
private theorem k265_12 : ClosedSkeleton12 w265_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_13 : List Int := [-1,6,6,-1,-6,-6,-6,1,6,1,1,1]
private theorem k265_13 : ClosedSkeleton12 w265_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket265 : List (List Int) := [w265_0,w265_1,w265_2,w265_3,w265_4,w265_5,w265_6,w265_7,w265_8,w265_9,w265_10,w265_11,w265_12,w265_13]
private theorem cov265 : dfaShardWords suffix265 6 = bucket265 := by decide +kernel
theorem close265 (v : List Int) (hv : v ∈ dfaShardWords suffix265 6) : ClosedSkeleton12 v := by
  rw [cov265] at hv
  simp only [bucket265,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k265_0
  · exact hv.symm ▸ k265_1
  · exact hv.symm ▸ k265_2
  · exact hv.symm ▸ k265_3
  · exact hv.symm ▸ k265_4
  · exact hv.symm ▸ k265_5
  · exact hv.symm ▸ k265_6
  · exact hv.symm ▸ k265_7
  · exact hv.symm ▸ k265_8
  · exact hv.symm ▸ k265_9
  · exact hv.symm ▸ k265_10
  · exact hv.symm ▸ k265_11
  · exact hv.symm ▸ k265_12
  · exact hv.symm ▸ k265_13
#print axioms close265
end AK3.Cost13.Batch
