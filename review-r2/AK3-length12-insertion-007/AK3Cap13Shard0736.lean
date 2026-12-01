import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix736 : List Int := [1,6,-1,-1,-1,6]
private def w736_0 : List Int := [-6,-1,6,6,1,1,1,6,-1,-1,-1,6]
private theorem k736_0 : ClosedSkeleton12 w736_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_1 : List Int := [-1,-6,-6,1,-6,1,1,6,-1,-1,-1,6]
private theorem k736_1 : ClosedSkeleton12 w736_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_2 : List Int := [-1,-6,-6,1,6,1,1,6,-1,-1,-1,6]
private theorem k736_2 : ClosedSkeleton12 w736_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_3 : List Int := [6,1,6,-1,-1,-6,1,6,-1,-1,-1,6]
private theorem k736_3 : ClosedSkeleton12 w736_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_4 : List Int := [-6,-6,1,6,1,-6,1,6,-1,-1,-1,6]
private theorem k736_4 : ClosedSkeleton12 w736_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_5 : List Int := [-1,6,-1,-6,-6,-6,1,6,-1,-1,-1,6]
private theorem k736_5 : ClosedSkeleton12 w736_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_6 : List Int := [6,1,-6,-1,-1,6,1,6,-1,-1,-1,6]
private theorem k736_6 : ClosedSkeleton12 w736_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_6 28 (by decide +kernel))
private def w736_7 : List Int := [6,6,1,-6,-1,6,1,6,-1,-1,-1,6]
private theorem k736_7 : ClosedSkeleton12 w736_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_8 : List Int := [-6,1,-6,1,1,6,1,6,-1,-1,-1,6]
private theorem k736_8 : ClosedSkeleton12 w736_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_9 : List Int := [-6,-6,1,-6,1,6,1,6,-1,-1,-1,6]
private theorem k736_9 : ClosedSkeleton12 w736_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_10 : List Int := [-1,-1,6,-1,6,6,1,6,-1,-1,-1,6]
private theorem k736_10 : ClosedSkeleton12 w736_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_10 28 (by decide +kernel))
private def w736_11 : List Int := [-1,6,-1,6,6,6,1,6,-1,-1,-1,6]
private theorem k736_11 : ClosedSkeleton12 w736_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_11 28 (by decide +kernel))
def bucket736 : List (List Int) := [w736_0,w736_1,w736_2,w736_3,w736_4,w736_5,w736_6,w736_7,w736_8,w736_9,w736_10,w736_11]
private theorem cov736 : dfaShardWords suffix736 6 = bucket736 := by decide +kernel
theorem close736 (v : List Int) (hv : v ∈ dfaShardWords suffix736 6) : ClosedSkeleton12 v := by
  rw [cov736] at hv
  simp only [bucket736,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k736_0
  · exact hv.symm ▸ k736_1
  · exact hv.symm ▸ k736_2
  · exact hv.symm ▸ k736_3
  · exact hv.symm ▸ k736_4
  · exact hv.symm ▸ k736_5
  · exact hv.symm ▸ k736_6
  · exact hv.symm ▸ k736_7
  · exact hv.symm ▸ k736_8
  · exact hv.symm ▸ k736_9
  · exact hv.symm ▸ k736_10
  · exact hv.symm ▸ k736_11
#print axioms close736
end AK3.Cost13.Batch
