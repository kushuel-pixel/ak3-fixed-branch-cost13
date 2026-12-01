import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix620 : List Int := [-6,-6,-6,-6,1,-6]
private def w620_0 : List Int := [6,-1,-1,6,-1,-1,-6,-6,-6,-6,1,-6]
private theorem k620_0 : ClosedSkeleton12 w620_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_1 : ClosedSkeleton12 w620_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_2 : List Int := [1,-6,1,1,-6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_2 : ClosedSkeleton12 w620_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_3 : List Int := [-6,-1,6,-1,6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_3 : ClosedSkeleton12 w620_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w620_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 28 (by decide +kernel))
private def w620_4 : List Int := [1,6,6,6,6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_4 : ClosedSkeleton12 w620_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_5 : List Int := [-1,-1,-6,-6,1,1,-6,-6,-6,-6,1,-6]
private theorem k620_5 : ClosedSkeleton12 w620_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_6 : List Int := [-6,1,-6,1,-6,1,-6,-6,-6,-6,1,-6]
private theorem k620_6 : ClosedSkeleton12 w620_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w620_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_6 28 (by decide +kernel))
private def w620_7 : List Int := [-6,-6,1,-6,-6,1,-6,-6,-6,-6,1,-6]
private theorem k620_7 : ClosedSkeleton12 w620_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_8 : List Int := [6,-1,-6,-1,6,1,-6,-6,-6,-6,1,-6]
private theorem k620_8 : ClosedSkeleton12 w620_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_9 : List Int := [6,-1,6,-1,6,1,-6,-6,-6,-6,1,-6]
private theorem k620_9 : ClosedSkeleton12 w620_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_10 : ClosedSkeleton12 w620_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_11 : List Int := [-6,1,6,6,-1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_11 : ClosedSkeleton12 w620_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w620_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_11 28 (by decide +kernel))
private def w620_12 : List Int := [1,6,1,6,1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_12 : ClosedSkeleton12 w620_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_13 : List Int := [6,1,6,6,1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_13 : ClosedSkeleton12 w620_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-6,-6,-6,1,-6]
private theorem k620_14 : ClosedSkeleton12 w620_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket620 : List (List Int) := [w620_0,w620_1,w620_2,w620_3,w620_4,w620_5,w620_6,w620_7,w620_8,w620_9,w620_10,w620_11,w620_12,w620_13,w620_14]
private theorem cov620 : dfaShardWords suffix620 6 = bucket620 := by decide +kernel
theorem close620 (v : List Int) (hv : v ∈ dfaShardWords suffix620 6) : ClosedSkeleton12 v := by
  rw [cov620] at hv
  simp only [bucket620,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k620_0
  · exact hv.symm ▸ k620_1
  · exact hv.symm ▸ k620_2
  · exact hv.symm ▸ k620_3
  · exact hv.symm ▸ k620_4
  · exact hv.symm ▸ k620_5
  · exact hv.symm ▸ k620_6
  · exact hv.symm ▸ k620_7
  · exact hv.symm ▸ k620_8
  · exact hv.symm ▸ k620_9
  · exact hv.symm ▸ k620_10
  · exact hv.symm ▸ k620_11
  · exact hv.symm ▸ k620_12
  · exact hv.symm ▸ k620_13
  · exact hv.symm ▸ k620_14
#print axioms close620
end AK3.Cost13.Batch
