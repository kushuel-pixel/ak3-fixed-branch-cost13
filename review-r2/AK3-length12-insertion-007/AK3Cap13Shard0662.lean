import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix662 : List Int := [6,1,-6,-1,-6,-6]
private def w662_0 : List Int := [6,6,-1,-1,-1,-1,6,1,-6,-1,-6,-6]
private theorem k662_0 : ClosedSkeleton12 w662_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_1 : List Int := [-1,6,6,-1,-1,-1,6,1,-6,-1,-6,-6]
private theorem k662_1 : ClosedSkeleton12 w662_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_2 : List Int := [-6,-1,6,1,-6,-1,6,1,-6,-1,-6,-6]
private theorem k662_2 : ClosedSkeleton12 w662_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_2 28 (by decide +kernel))
private def w662_3 : List Int := [6,-1,-6,1,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_3 : ClosedSkeleton12 w662_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_4 : List Int := [6,-1,6,1,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_4 : ClosedSkeleton12 w662_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_5 : List Int := [-1,-1,-1,6,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_5 : ClosedSkeleton12 w662_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_5 28 (by decide +kernel))
private def w662_6 : List Int := [1,1,1,6,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_6 : ClosedSkeleton12 w662_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_7 : List Int := [-1,6,6,1,1,1,6,1,-6,-1,-6,-6]
private theorem k662_7 : ClosedSkeleton12 w662_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_8 : List Int := [-6,-6,-6,-6,1,1,6,1,-6,-1,-6,-6]
private theorem k662_8 : ClosedSkeleton12 w662_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_9 : List Int := [-6,1,6,-1,-6,1,6,1,-6,-1,-6,-6]
private theorem k662_9 : ClosedSkeleton12 w662_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_10 : List Int := [-6,1,6,1,-6,1,6,1,-6,-1,-6,-6]
private theorem k662_10 : ClosedSkeleton12 w662_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_11 : List Int := [6,1,-6,-1,6,1,6,1,-6,-1,-6,-6]
private theorem k662_11 : ClosedSkeleton12 w662_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_11 28 (by decide +kernel))
private def w662_12 : List Int := [-1,6,1,-6,-1,6,6,1,-6,-1,-6,-6]
private theorem k662_12 : ClosedSkeleton12 w662_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_13 : List Int := [-1,6,1,6,-1,6,6,1,-6,-1,-6,-6]
private theorem k662_13 : ClosedSkeleton12 w662_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_14 : List Int := [1,6,-1,-6,1,6,6,1,-6,-1,-6,-6]
private theorem k662_14 : ClosedSkeleton12 w662_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_15 : List Int := [-1,-1,-1,-1,6,6,6,1,-6,-1,-6,-6]
private theorem k662_15 : ClosedSkeleton12 w662_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_16 : List Int := [-6,1,1,6,6,6,6,1,-6,-1,-6,-6]
private theorem k662_16 : ClosedSkeleton12 w662_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket662 : List (List Int) := [w662_0,w662_1,w662_2,w662_3,w662_4,w662_5,w662_6,w662_7,w662_8,w662_9,w662_10,w662_11,w662_12,w662_13,w662_14,w662_15,w662_16]
private theorem cov662 : dfaShardWords suffix662 6 = bucket662 := by decide +kernel
theorem close662 (v : List Int) (hv : v ∈ dfaShardWords suffix662 6) : ClosedSkeleton12 v := by
  rw [cov662] at hv
  simp only [bucket662,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k662_0
  · exact hv.symm ▸ k662_1
  · exact hv.symm ▸ k662_2
  · exact hv.symm ▸ k662_3
  · exact hv.symm ▸ k662_4
  · exact hv.symm ▸ k662_5
  · exact hv.symm ▸ k662_6
  · exact hv.symm ▸ k662_7
  · exact hv.symm ▸ k662_8
  · exact hv.symm ▸ k662_9
  · exact hv.symm ▸ k662_10
  · exact hv.symm ▸ k662_11
  · exact hv.symm ▸ k662_12
  · exact hv.symm ▸ k662_13
  · exact hv.symm ▸ k662_14
  · exact hv.symm ▸ k662_15
  · exact hv.symm ▸ k662_16
#print axioms close662
end AK3.Cost13.Batch
