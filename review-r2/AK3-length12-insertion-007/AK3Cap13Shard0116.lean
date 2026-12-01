import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix116 : List Int := [6,6,1,1,-6,-1]
private def w116_0 : List Int := [1,-6,-1,-6,-1,-1,6,6,1,1,-6,-1]
private theorem k116_0 : ClosedSkeleton12 w116_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_1 : List Int := [1,-6,1,-6,-1,-1,6,6,1,1,-6,-1]
private theorem k116_1 : ClosedSkeleton12 w116_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_2 : List Int := [-1,-6,-6,-1,6,-1,6,6,1,1,-6,-1]
private theorem k116_2 : ClosedSkeleton12 w116_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w116_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_2 28 (by decide +kernel))
private def w116_3 : List Int := [-1,6,-1,6,1,1,6,6,1,1,-6,-1]
private theorem k116_3 : ClosedSkeleton12 w116_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_4 : List Int := [1,6,6,-1,-6,1,6,6,1,1,-6,-1]
private theorem k116_4 : ClosedSkeleton12 w116_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_5 : List Int := [1,6,6,1,-6,1,6,6,1,1,-6,-1]
private theorem k116_5 : ClosedSkeleton12 w116_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_6 : List Int := [1,1,1,1,6,1,6,6,1,1,-6,-1]
private theorem k116_6 : ClosedSkeleton12 w116_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_7 : List Int := [-6,-6,-1,-6,-1,6,6,6,1,1,-6,-1]
private theorem k116_7 : ClosedSkeleton12 w116_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_8 : List Int := [-6,-6,-1,6,-1,6,6,6,1,1,-6,-1]
private theorem k116_8 : ClosedSkeleton12 w116_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w116_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 28 (by decide +kernel))
private def w116_9 : List Int := [6,-1,-6,1,1,6,6,6,1,1,-6,-1]
private theorem k116_9 : ClosedSkeleton12 w116_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w116_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_9 28 (by decide +kernel))
private def w116_10 : List Int := [6,-1,6,1,1,6,6,6,1,1,-6,-1]
private theorem k116_10 : ClosedSkeleton12 w116_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_11 : List Int := [-1,-1,-1,6,1,6,6,6,1,1,-6,-1]
private theorem k116_11 : ClosedSkeleton12 w116_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_12 : List Int := [1,1,1,6,1,6,6,6,1,1,-6,-1]
private theorem k116_12 : ClosedSkeleton12 w116_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_13 : List Int := [1,6,1,6,6,6,6,6,1,1,-6,-1]
private theorem k116_13 : ClosedSkeleton12 w116_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_14 : List Int := [6,1,6,6,6,6,6,6,1,1,-6,-1]
private theorem k116_14 : ClosedSkeleton12 w116_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket116 : List (List Int) := [w116_0,w116_1,w116_2,w116_3,w116_4,w116_5,w116_6,w116_7,w116_8,w116_9,w116_10,w116_11,w116_12,w116_13,w116_14]
private theorem cov116 : dfaShardWords suffix116 6 = bucket116 := by decide +kernel
theorem close116 (v : List Int) (hv : v ∈ dfaShardWords suffix116 6) : ClosedSkeleton12 v := by
  rw [cov116] at hv
  simp only [bucket116,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k116_0
  · exact hv.symm ▸ k116_1
  · exact hv.symm ▸ k116_2
  · exact hv.symm ▸ k116_3
  · exact hv.symm ▸ k116_4
  · exact hv.symm ▸ k116_5
  · exact hv.symm ▸ k116_6
  · exact hv.symm ▸ k116_7
  · exact hv.symm ▸ k116_8
  · exact hv.symm ▸ k116_9
  · exact hv.symm ▸ k116_10
  · exact hv.symm ▸ k116_11
  · exact hv.symm ▸ k116_12
  · exact hv.symm ▸ k116_13
  · exact hv.symm ▸ k116_14
#print axioms close116
end AK3.Cost13.Batch
