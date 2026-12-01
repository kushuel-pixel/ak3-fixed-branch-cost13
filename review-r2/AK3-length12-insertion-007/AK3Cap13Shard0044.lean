import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix44 : List Int := [6,6,1,-6,-1,-1]
private def w44_0 : List Int := [6,-1,-1,-6,-1,-1,6,6,1,-6,-1,-1]
private theorem k44_0 : ClosedSkeleton12 w44_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_1 : List Int := [-1,-6,1,1,-6,-1,6,6,1,-6,-1,-1]
private theorem k44_1 : ClosedSkeleton12 w44_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_2 : List Int := [-6,1,6,-1,6,-1,6,6,1,-6,-1,-1]
private theorem k44_2 : ClosedSkeleton12 w44_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_3 : List Int := [-6,1,6,1,6,-1,6,6,1,-6,-1,-1]
private theorem k44_3 : ClosedSkeleton12 w44_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_4 : List Int := [6,6,1,6,6,-1,6,6,1,-6,-1,-1]
private theorem k44_4 : ClosedSkeleton12 w44_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_5 : List Int := [-6,-1,-1,-6,1,1,6,6,1,-6,-1,-1]
private theorem k44_5 : ClosedSkeleton12 w44_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_6 : List Int := [6,-1,-6,-1,-6,1,6,6,1,-6,-1,-1]
private theorem k44_6 : ClosedSkeleton12 w44_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w44_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_6 28 (by decide +kernel))
private def w44_7 : List Int := [6,-1,6,-1,-6,1,6,6,1,-6,-1,-1]
private theorem k44_7 : ClosedSkeleton12 w44_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_8 : List Int := [1,6,-1,-1,6,1,6,6,1,-6,-1,-1]
private theorem k44_8 : ClosedSkeleton12 w44_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_9 : List Int := [-6,-6,1,6,6,1,6,6,1,-6,-1,-1]
private theorem k44_9 : ClosedSkeleton12 w44_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_10 : List Int := [1,-6,-1,-6,-1,6,6,6,1,-6,-1,-1]
private theorem k44_10 : ClosedSkeleton12 w44_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_11 : List Int := [1,-6,1,-6,-1,6,6,6,1,-6,-1,-1]
private theorem k44_11 : ClosedSkeleton12 w44_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_12 : List Int := [-1,-1,6,1,1,6,6,6,1,-6,-1,-1]
private theorem k44_12 : ClosedSkeleton12 w44_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_13 : List Int := [6,1,-6,-6,1,6,6,6,1,-6,-1,-1]
private theorem k44_13 : ClosedSkeleton12 w44_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w44_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_13 28 (by decide +kernel))
private def w44_14 : List Int := [-1,-6,-6,-1,6,6,6,6,1,-6,-1,-1]
private theorem k44_14 : ClosedSkeleton12 w44_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w44_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_14 28 (by decide +kernel))
def bucket44 : List (List Int) := [w44_0,w44_1,w44_2,w44_3,w44_4,w44_5,w44_6,w44_7,w44_8,w44_9,w44_10,w44_11,w44_12,w44_13,w44_14]
private theorem cov44 : dfaShardWords suffix44 6 = bucket44 := by decide +kernel
theorem close44 (v : List Int) (hv : v ∈ dfaShardWords suffix44 6) : ClosedSkeleton12 v := by
  rw [cov44] at hv
  simp only [bucket44,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k44_0
  · exact hv.symm ▸ k44_1
  · exact hv.symm ▸ k44_2
  · exact hv.symm ▸ k44_3
  · exact hv.symm ▸ k44_4
  · exact hv.symm ▸ k44_5
  · exact hv.symm ▸ k44_6
  · exact hv.symm ▸ k44_7
  · exact hv.symm ▸ k44_8
  · exact hv.symm ▸ k44_9
  · exact hv.symm ▸ k44_10
  · exact hv.symm ▸ k44_11
  · exact hv.symm ▸ k44_12
  · exact hv.symm ▸ k44_13
  · exact hv.symm ▸ k44_14
#print axioms close44
end AK3.Cost13.Batch
