import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix29 : List Int := [6,-1,-1,-6,-1,-1]
private def w29_0 : List Int := [-1,6,-1,-1,-1,-1,6,-1,-1,-6,-1,-1]
private theorem k29_0 : ClosedSkeleton12 w29_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_1 : List Int := [-6,-6,-6,-1,6,-1,6,-1,-1,-6,-1,-1]
private theorem k29_1 : ClosedSkeleton12 w29_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_2 : List Int := [6,6,6,-1,6,-1,6,-1,-1,-6,-1,-1]
private theorem k29_2 : ClosedSkeleton12 w29_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_3 : List Int := [6,6,-1,-6,1,1,6,-1,-1,-6,-1,-1]
private theorem k29_3 : ClosedSkeleton12 w29_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w29_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_3 28 (by decide +kernel))
private def w29_4 : List Int := [1,1,6,1,-6,1,6,-1,-1,-6,-1,-1]
private theorem k29_4 : ClosedSkeleton12 w29_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_5 : List Int := [-1,6,1,-6,-6,1,6,-1,-1,-6,-1,-1]
private theorem k29_5 : ClosedSkeleton12 w29_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w29_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_5 28 (by decide +kernel))
private def w29_6 : List Int := [1,1,6,1,6,1,6,-1,-1,-6,-1,-1]
private theorem k29_6 : ClosedSkeleton12 w29_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w29_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_6 28 (by decide +kernel))
private def w29_7 : List Int := [-1,6,1,6,6,1,6,-1,-1,-6,-1,-1]
private theorem k29_7 : ClosedSkeleton12 w29_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w29_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w29_7 28 (by decide +kernel))
private def w29_8 : List Int := [-6,-1,-1,-6,-1,6,6,-1,-1,-6,-1,-1]
private theorem k29_8 : ClosedSkeleton12 w29_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_9 : List Int := [6,-1,-1,-6,1,6,6,-1,-1,-6,-1,-1]
private theorem k29_9 : ClosedSkeleton12 w29_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_10 : List Int := [1,6,1,1,6,6,6,-1,-1,-6,-1,-1]
private theorem k29_10 : ClosedSkeleton12 w29_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w29_11 : List Int := [6,1,6,1,6,6,6,-1,-1,-6,-1,-1]
private theorem k29_11 : ClosedSkeleton12 w29_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket29 : List (List Int) := [w29_0,w29_1,w29_2,w29_3,w29_4,w29_5,w29_6,w29_7,w29_8,w29_9,w29_10,w29_11]
private theorem cov29 : dfaShardWords suffix29 6 = bucket29 := by decide +kernel
theorem close29 (v : List Int) (hv : v ∈ dfaShardWords suffix29 6) : ClosedSkeleton12 v := by
  rw [cov29] at hv
  simp only [bucket29,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k29_0
  · exact hv.symm ▸ k29_1
  · exact hv.symm ▸ k29_2
  · exact hv.symm ▸ k29_3
  · exact hv.symm ▸ k29_4
  · exact hv.symm ▸ k29_5
  · exact hv.symm ▸ k29_6
  · exact hv.symm ▸ k29_7
  · exact hv.symm ▸ k29_8
  · exact hv.symm ▸ k29_9
  · exact hv.symm ▸ k29_10
  · exact hv.symm ▸ k29_11
#print axioms close29
end AK3.Cost13.Batch
