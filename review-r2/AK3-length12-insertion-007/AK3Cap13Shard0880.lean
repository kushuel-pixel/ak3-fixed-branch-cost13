import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix880 : List Int := [1,6,1,6,1,6]
private def w880_0 : List Int := [1,6,1,1,1,1,1,6,1,6,1,6]
private theorem k880_0 : ClosedSkeleton12 w880_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_1 : List Int := [6,1,6,1,1,1,1,6,1,6,1,6]
private theorem k880_1 : ClosedSkeleton12 w880_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_2 : List Int := [-1,-1,-6,-1,-6,1,1,6,1,6,1,6]
private theorem k880_2 : ClosedSkeleton12 w880_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_3 : List Int := [-1,-1,-6,1,-6,1,1,6,1,6,1,6]
private theorem k880_3 : ClosedSkeleton12 w880_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_4 : List Int := [-6,-6,-6,1,6,1,1,6,1,6,1,6]
private theorem k880_4 : ClosedSkeleton12 w880_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_5 : List Int := [6,6,6,1,6,1,1,6,1,6,1,6]
private theorem k880_5 : ClosedSkeleton12 w880_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_5 28 (by decide +kernel))
private def w880_6 : List Int := [1,-6,-1,6,6,1,1,6,1,6,1,6]
private theorem k880_6 : ClosedSkeleton12 w880_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_7 : List Int := [1,-6,1,6,6,1,1,6,1,6,1,6]
private theorem k880_7 : ClosedSkeleton12 w880_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_7 28 (by decide +kernel))
private def w880_8 : List Int := [-6,-1,-1,-6,1,-6,1,6,1,6,1,6]
private theorem k880_8 : ClosedSkeleton12 w880_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_9 : List Int := [6,-1,-6,-1,-6,-6,1,6,1,6,1,6]
private theorem k880_9 : ClosedSkeleton12 w880_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_10 : List Int := [6,-1,6,-1,-6,-6,1,6,1,6,1,6]
private theorem k880_10 : ClosedSkeleton12 w880_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_11 : List Int := [6,1,1,-6,-1,6,1,6,1,6,1,6]
private theorem k880_11 : ClosedSkeleton12 w880_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_12 : List Int := [6,1,1,6,-1,6,1,6,1,6,1,6]
private theorem k880_12 : ClosedSkeleton12 w880_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_13 : List Int := [6,6,6,6,1,6,1,6,1,6,1,6]
private theorem k880_13 : ClosedSkeleton12 w880_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_14 : List Int := [-6,1,-6,1,6,6,1,6,1,6,1,6]
private theorem k880_14 : ClosedSkeleton12 w880_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket880 : List (List Int) := [w880_0,w880_1,w880_2,w880_3,w880_4,w880_5,w880_6,w880_7,w880_8,w880_9,w880_10,w880_11,w880_12,w880_13,w880_14]
private theorem cov880 : dfaShardWords suffix880 6 = bucket880 := by decide +kernel
theorem close880 (v : List Int) (hv : v ∈ dfaShardWords suffix880 6) : ClosedSkeleton12 v := by
  rw [cov880] at hv
  simp only [bucket880,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k880_0
  · exact hv.symm ▸ k880_1
  · exact hv.symm ▸ k880_2
  · exact hv.symm ▸ k880_3
  · exact hv.symm ▸ k880_4
  · exact hv.symm ▸ k880_5
  · exact hv.symm ▸ k880_6
  · exact hv.symm ▸ k880_7
  · exact hv.symm ▸ k880_8
  · exact hv.symm ▸ k880_9
  · exact hv.symm ▸ k880_10
  · exact hv.symm ▸ k880_11
  · exact hv.symm ▸ k880_12
  · exact hv.symm ▸ k880_13
  · exact hv.symm ▸ k880_14
#print axioms close880
end AK3.Cost13.Batch
