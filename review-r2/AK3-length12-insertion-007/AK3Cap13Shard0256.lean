import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix256 : List Int := [-6,1,-6,1,1,1]
private def w256_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,-6,1,1,1]
private theorem k256_0 : ClosedSkeleton12 w256_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w256_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_0 28 (by decide +kernel))
private def w256_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,-6,1,1,1]
private theorem k256_1 : ClosedSkeleton12 w256_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_2 : List Int := [1,-6,1,1,-6,-1,-6,1,-6,1,1,1]
private theorem k256_2 : ClosedSkeleton12 w256_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,-6,1,1,1]
private theorem k256_3 : ClosedSkeleton12 w256_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_4 : List Int := [1,6,6,6,6,-1,-6,1,-6,1,1,1]
private theorem k256_4 : ClosedSkeleton12 w256_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,-6,1,1,1]
private theorem k256_5 : ClosedSkeleton12 w256_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_6 : List Int := [-6,1,-6,1,-6,1,-6,1,-6,1,1,1]
private theorem k256_6 : ClosedSkeleton12 w256_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 28 (by decide +kernel))
private def w256_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,-6,1,1,1]
private theorem k256_7 : ClosedSkeleton12 w256_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_8 : List Int := [6,-1,-6,-1,6,1,-6,1,-6,1,1,1]
private theorem k256_8 : ClosedSkeleton12 w256_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_9 : List Int := [6,-1,6,-1,6,1,-6,1,-6,1,1,1]
private theorem k256_9 : ClosedSkeleton12 w256_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,-6,1,1,1]
private theorem k256_10 : ClosedSkeleton12 w256_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_11 : List Int := [-6,1,6,6,-1,-6,-6,1,-6,1,1,1]
private theorem k256_11 : ClosedSkeleton12 w256_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_12 : List Int := [1,6,1,6,1,-6,-6,1,-6,1,1,1]
private theorem k256_12 : ClosedSkeleton12 w256_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w256_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w256_12 28 (by decide +kernel))
private def w256_13 : List Int := [6,1,6,6,1,-6,-6,1,-6,1,1,1]
private theorem k256_13 : ClosedSkeleton12 w256_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,-6,1,1,1]
private theorem k256_14 : ClosedSkeleton12 w256_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 28 (by decide +kernel))
def bucket256 : List (List Int) := [w256_0,w256_1,w256_2,w256_3,w256_4,w256_5,w256_6,w256_7,w256_8,w256_9,w256_10,w256_11,w256_12,w256_13,w256_14]
private theorem cov256 : dfaShardWords suffix256 6 = bucket256 := by decide +kernel
theorem close256 (v : List Int) (hv : v ∈ dfaShardWords suffix256 6) : ClosedSkeleton12 v := by
  rw [cov256] at hv
  simp only [bucket256,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k256_0
  · exact hv.symm ▸ k256_1
  · exact hv.symm ▸ k256_2
  · exact hv.symm ▸ k256_3
  · exact hv.symm ▸ k256_4
  · exact hv.symm ▸ k256_5
  · exact hv.symm ▸ k256_6
  · exact hv.symm ▸ k256_7
  · exact hv.symm ▸ k256_8
  · exact hv.symm ▸ k256_9
  · exact hv.symm ▸ k256_10
  · exact hv.symm ▸ k256_11
  · exact hv.symm ▸ k256_12
  · exact hv.symm ▸ k256_13
  · exact hv.symm ▸ k256_14
#print axioms close256
end AK3.Cost13.Batch
