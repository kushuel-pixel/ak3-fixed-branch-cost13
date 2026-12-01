import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix264 : List Int := [1,1,6,1,1,1]
private def w264_0 : List Int := [-1,-1,-1,-1,-6,1,1,1,6,1,1,1]
private theorem k264_0 : ClosedSkeleton12 w264_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_1 : List Int := [-6,-1,6,-1,-1,-6,1,1,6,1,1,1]
private theorem k264_1 : ClosedSkeleton12 w264_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_2 : List Int := [1,-6,-6,-6,-1,-6,1,1,6,1,1,1]
private theorem k264_2 : ClosedSkeleton12 w264_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w264_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_2 28 (by decide +kernel))
private def w264_3 : List Int := [1,6,6,6,-1,-6,1,1,6,1,1,1]
private theorem k264_3 : ClosedSkeleton12 w264_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_4 : List Int := [-1,-6,-6,-6,1,-6,1,1,6,1,1,1]
private theorem k264_4 : ClosedSkeleton12 w264_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w264_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_4 28 (by decide +kernel))
private def w264_5 : List Int := [6,6,-1,6,1,-6,1,1,6,1,1,1]
private theorem k264_5 : ClosedSkeleton12 w264_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_6 : List Int := [-1,6,6,6,1,-6,1,1,6,1,1,1]
private theorem k264_6 : ClosedSkeleton12 w264_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_7 : List Int := [6,-1,-1,-1,-6,-6,1,1,6,1,1,1]
private theorem k264_7 : ClosedSkeleton12 w264_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_8 : List Int := [6,1,1,1,-6,-6,1,1,6,1,1,1]
private theorem k264_8 : ClosedSkeleton12 w264_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w264_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_8 28 (by decide +kernel))
private def w264_9 : List Int := [-1,-6,1,-6,-6,-6,1,1,6,1,1,1]
private theorem k264_9 : ClosedSkeleton12 w264_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_10 : List Int := [6,-1,-6,-1,-1,6,1,1,6,1,1,1]
private theorem k264_10 : ClosedSkeleton12 w264_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_11 : List Int := [6,-1,6,-1,-1,6,1,1,6,1,1,1]
private theorem k264_11 : ClosedSkeleton12 w264_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_12 : List Int := [-6,-6,-1,-6,1,6,1,1,6,1,1,1]
private theorem k264_12 : ClosedSkeleton12 w264_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_13 : List Int := [-6,-6,-1,6,1,6,1,1,6,1,1,1]
private theorem k264_13 : ClosedSkeleton12 w264_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_14 : List Int := [-1,-6,1,6,6,6,1,1,6,1,1,1]
private theorem k264_14 : ClosedSkeleton12 w264_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket264 : List (List Int) := [w264_0,w264_1,w264_2,w264_3,w264_4,w264_5,w264_6,w264_7,w264_8,w264_9,w264_10,w264_11,w264_12,w264_13,w264_14]
private theorem cov264 : dfaShardWords suffix264 6 = bucket264 := by decide +kernel
theorem close264 (v : List Int) (hv : v ∈ dfaShardWords suffix264 6) : ClosedSkeleton12 v := by
  rw [cov264] at hv
  simp only [bucket264,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k264_0
  · exact hv.symm ▸ k264_1
  · exact hv.symm ▸ k264_2
  · exact hv.symm ▸ k264_3
  · exact hv.symm ▸ k264_4
  · exact hv.symm ▸ k264_5
  · exact hv.symm ▸ k264_6
  · exact hv.symm ▸ k264_7
  · exact hv.symm ▸ k264_8
  · exact hv.symm ▸ k264_9
  · exact hv.symm ▸ k264_10
  · exact hv.symm ▸ k264_11
  · exact hv.symm ▸ k264_12
  · exact hv.symm ▸ k264_13
  · exact hv.symm ▸ k264_14
#print axioms close264
end AK3.Cost13.Batch
