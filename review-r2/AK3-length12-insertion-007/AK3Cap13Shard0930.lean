import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix930 : List Int := [1,1,-6,1,6,6]
private def w930_0 : List Int := [-1,-1,6,1,1,1,1,1,-6,1,6,6]
private theorem k930_0 : ClosedSkeleton12 w930_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_1 : List Int := [6,1,-6,-6,1,1,1,1,-6,1,6,6]
private theorem k930_1 : ClosedSkeleton12 w930_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_2 : List Int := [-1,-6,-6,-1,6,1,1,1,-6,1,6,6]
private theorem k930_2 : ClosedSkeleton12 w930_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_3 : List Int := [1,-6,-1,-1,-1,-6,1,1,-6,1,6,6]
private theorem k930_3 : ClosedSkeleton12 w930_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_4 : List Int := [1,-6,1,1,1,-6,1,1,-6,1,6,6]
private theorem k930_4 : ClosedSkeleton12 w930_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w930_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w930_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_4 28 (by decide +kernel))
private def w930_5 : List Int := [-6,-6,-6,1,-6,-6,1,1,-6,1,6,6]
private theorem k930_5 : ClosedSkeleton12 w930_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_6 : List Int := [6,6,6,1,-6,-6,1,1,-6,1,6,6]
private theorem k930_6 : ClosedSkeleton12 w930_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_7 : List Int := [-1,-6,-6,-6,-1,6,1,1,-6,1,6,6]
private theorem k930_7 : ClosedSkeleton12 w930_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_8 : List Int := [6,6,-1,6,-1,6,1,1,-6,1,6,6]
private theorem k930_8 : ClosedSkeleton12 w930_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_9 : List Int := [-1,6,6,6,-1,6,1,1,-6,1,6,6]
private theorem k930_9 : ClosedSkeleton12 w930_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_10 : List Int := [-6,-1,6,1,1,6,1,1,-6,1,6,6]
private theorem k930_10 : ClosedSkeleton12 w930_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w930_11 : List Int := [-1,-1,-6,-1,6,6,1,1,-6,1,6,6]
private theorem k930_11 : ClosedSkeleton12 w930_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w930_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w930_11 28 (by decide +kernel))
private def w930_12 : List Int := [-1,-1,-6,1,6,6,1,1,-6,1,6,6]
private theorem k930_12 : ClosedSkeleton12 w930_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket930 : List (List Int) := [w930_0,w930_1,w930_2,w930_3,w930_4,w930_5,w930_6,w930_7,w930_8,w930_9,w930_10,w930_11,w930_12]
private theorem cov930 : dfaShardWords suffix930 6 = bucket930 := by decide +kernel
theorem close930 (v : List Int) (hv : v ∈ dfaShardWords suffix930 6) : ClosedSkeleton12 v := by
  rw [cov930] at hv
  simp only [bucket930,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k930_0
  · exact hv.symm ▸ k930_1
  · exact hv.symm ▸ k930_2
  · exact hv.symm ▸ k930_3
  · exact hv.symm ▸ k930_4
  · exact hv.symm ▸ k930_5
  · exact hv.symm ▸ k930_6
  · exact hv.symm ▸ k930_7
  · exact hv.symm ▸ k930_8
  · exact hv.symm ▸ k930_9
  · exact hv.symm ▸ k930_10
  · exact hv.symm ▸ k930_11
  · exact hv.symm ▸ k930_12
#print axioms close930
end AK3.Cost13.Batch
