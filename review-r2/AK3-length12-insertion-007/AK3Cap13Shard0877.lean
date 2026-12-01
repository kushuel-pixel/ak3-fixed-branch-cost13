import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix877 : List Int := [1,-6,1,6,1,6]
private def w877_0 : List Int := [-1,6,1,1,1,1,1,-6,1,6,1,6]
private theorem k877_0 : ClosedSkeleton12 w877_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_1 : List Int := [-6,-6,-6,-1,6,1,1,-6,1,6,1,6]
private theorem k877_1 : ClosedSkeleton12 w877_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_2 : List Int := [6,6,6,-1,6,1,1,-6,1,6,1,6]
private theorem k877_2 : ClosedSkeleton12 w877_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_3 : List Int := [-1,-6,-6,-1,-1,-6,1,-6,1,6,1,6]
private theorem k877_3 : ClosedSkeleton12 w877_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w877_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_3 28 (by decide +kernel))
private def w877_4 : List Int := [-6,1,1,-6,1,-6,1,-6,1,6,1,6]
private theorem k877_4 : ClosedSkeleton12 w877_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_4 28 (by decide +kernel))
private def w877_5 : List Int := [1,1,-6,-6,1,-6,1,-6,1,6,1,6]
private theorem k877_5 : ClosedSkeleton12 w877_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_6 : List Int := [-1,6,-1,-1,-6,-6,1,-6,1,6,1,6]
private theorem k877_6 : ClosedSkeleton12 w877_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_7 : List Int := [-6,-1,-6,1,-6,-6,1,-6,1,6,1,6]
private theorem k877_7 : ClosedSkeleton12 w877_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_7 28 (by decide +kernel))
private def w877_8 : List Int := [-1,-6,-6,-1,-1,6,1,-6,1,6,1,6]
private theorem k877_8 : ClosedSkeleton12 w877_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_9 : List Int := [-6,1,1,-6,1,6,1,-6,1,6,1,6]
private theorem k877_9 : ClosedSkeleton12 w877_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_10 : List Int := [1,1,-6,-6,1,6,1,-6,1,6,1,6]
private theorem k877_10 : ClosedSkeleton12 w877_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_11 : List Int := [-1,6,-1,-1,6,6,1,-6,1,6,1,6]
private theorem k877_11 : ClosedSkeleton12 w877_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_12 : List Int := [-6,-1,-6,1,6,6,1,-6,1,6,1,6]
private theorem k877_12 : ClosedSkeleton12 w877_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket877 : List (List Int) := [w877_0,w877_1,w877_2,w877_3,w877_4,w877_5,w877_6,w877_7,w877_8,w877_9,w877_10,w877_11,w877_12]
private theorem cov877 : dfaShardWords suffix877 6 = bucket877 := by decide +kernel
theorem close877 (v : List Int) (hv : v ∈ dfaShardWords suffix877 6) : ClosedSkeleton12 v := by
  rw [cov877] at hv
  simp only [bucket877,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k877_0
  · exact hv.symm ▸ k877_1
  · exact hv.symm ▸ k877_2
  · exact hv.symm ▸ k877_3
  · exact hv.symm ▸ k877_4
  · exact hv.symm ▸ k877_5
  · exact hv.symm ▸ k877_6
  · exact hv.symm ▸ k877_7
  · exact hv.symm ▸ k877_8
  · exact hv.symm ▸ k877_9
  · exact hv.symm ▸ k877_10
  · exact hv.symm ▸ k877_11
  · exact hv.symm ▸ k877_12
#print axioms close877
end AK3.Cost13.Batch
