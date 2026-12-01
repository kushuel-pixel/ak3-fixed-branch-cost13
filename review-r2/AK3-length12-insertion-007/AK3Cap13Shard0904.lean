import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix904 : List Int := [-6,1,-6,-1,6,6]
private def w904_0 : List Int := [6,6,-1,-1,-1,-1,-6,1,-6,-1,6,6]
private theorem k904_0 : ClosedSkeleton12 w904_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_1 : List Int := [-1,6,6,-1,-1,-1,-6,1,-6,-1,6,6]
private theorem k904_1 : ClosedSkeleton12 w904_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_2 : List Int := [-6,-1,6,1,-6,-1,-6,1,-6,-1,6,6]
private theorem k904_2 : ClosedSkeleton12 w904_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_3 : List Int := [6,-1,-6,1,6,-1,-6,1,-6,-1,6,6]
private theorem k904_3 : ClosedSkeleton12 w904_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_4 : List Int := [6,-1,6,1,6,-1,-6,1,-6,-1,6,6]
private theorem k904_4 : ClosedSkeleton12 w904_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_5 : List Int := [-1,-1,-1,6,6,-1,-6,1,-6,-1,6,6]
private theorem k904_5 : ClosedSkeleton12 w904_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_6 : List Int := [1,1,1,6,6,-1,-6,1,-6,-1,6,6]
private theorem k904_6 : ClosedSkeleton12 w904_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w904_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_6 28 (by decide +kernel))
private def w904_7 : List Int := [-1,6,6,1,1,1,-6,1,-6,-1,6,6]
private theorem k904_7 : ClosedSkeleton12 w904_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_8 : List Int := [-6,-6,-6,-6,1,1,-6,1,-6,-1,6,6]
private theorem k904_8 : ClosedSkeleton12 w904_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_9 : List Int := [-6,1,6,-1,-6,1,-6,1,-6,-1,6,6]
private theorem k904_9 : ClosedSkeleton12 w904_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_10 : List Int := [-6,1,6,1,-6,1,-6,1,-6,-1,6,6]
private theorem k904_10 : ClosedSkeleton12 w904_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_11 : List Int := [6,1,-6,-1,6,1,-6,1,-6,-1,6,6]
private theorem k904_11 : ClosedSkeleton12 w904_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_12 : List Int := [-1,-6,1,6,-1,-6,-6,1,-6,-1,6,6]
private theorem k904_12 : ClosedSkeleton12 w904_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_13 : List Int := [-6,-6,-6,1,1,-6,-6,1,-6,-1,6,6]
private theorem k904_13 : ClosedSkeleton12 w904_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w904_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_13 28 (by decide +kernel))
private def w904_14 : List Int := [6,6,6,1,1,-6,-6,1,-6,-1,6,6]
private theorem k904_14 : ClosedSkeleton12 w904_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_15 : List Int := [1,-6,-1,6,1,-6,-6,1,-6,-1,6,6]
private theorem k904_15 : ClosedSkeleton12 w904_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_15 28 (by decide +kernel))
private def w904_16 : List Int := [1,-6,1,6,1,-6,-6,1,-6,-1,6,6]
private theorem k904_16 : ClosedSkeleton12 w904_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_17 : List Int := [-6,1,1,-6,-6,-6,-6,1,-6,-1,6,6]
private theorem k904_17 : ClosedSkeleton12 w904_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_18 : List Int := [1,1,-6,-6,-6,-6,-6,1,-6,-1,6,6]
private theorem k904_18 : ClosedSkeleton12 w904_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket904 : List (List Int) := [w904_0,w904_1,w904_2,w904_3,w904_4,w904_5,w904_6,w904_7,w904_8,w904_9,w904_10,w904_11,w904_12,w904_13,w904_14,w904_15,w904_16,w904_17,w904_18]
private theorem cov904 : dfaShardWords suffix904 6 = bucket904 := by decide +kernel
theorem close904 (v : List Int) (hv : v ∈ dfaShardWords suffix904 6) : ClosedSkeleton12 v := by
  rw [cov904] at hv
  simp only [bucket904,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k904_0
  · exact hv.symm ▸ k904_1
  · exact hv.symm ▸ k904_2
  · exact hv.symm ▸ k904_3
  · exact hv.symm ▸ k904_4
  · exact hv.symm ▸ k904_5
  · exact hv.symm ▸ k904_6
  · exact hv.symm ▸ k904_7
  · exact hv.symm ▸ k904_8
  · exact hv.symm ▸ k904_9
  · exact hv.symm ▸ k904_10
  · exact hv.symm ▸ k904_11
  · exact hv.symm ▸ k904_12
  · exact hv.symm ▸ k904_13
  · exact hv.symm ▸ k904_14
  · exact hv.symm ▸ k904_15
  · exact hv.symm ▸ k904_16
  · exact hv.symm ▸ k904_17
  · exact hv.symm ▸ k904_18
#print axioms close904
end AK3.Cost13.Batch
