import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix450 : List Int := [-1,-1,6,1,6,1]
private def w450_0 : List Int := [6,-1,-1,6,-1,-1,-1,-1,6,1,6,1]
private theorem k450_0 : ClosedSkeleton12 w450_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_1 : List Int := [1,-6,-1,-1,-6,-1,-1,-1,6,1,6,1]
private theorem k450_1 : ClosedSkeleton12 w450_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_2 : List Int := [1,-6,1,1,-6,-1,-1,-1,6,1,6,1]
private theorem k450_2 : ClosedSkeleton12 w450_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_3 : List Int := [-6,-1,6,-1,6,-1,-1,-1,6,1,6,1]
private theorem k450_3 : ClosedSkeleton12 w450_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_4 : List Int := [1,6,6,6,6,-1,-1,-1,6,1,6,1]
private theorem k450_4 : ClosedSkeleton12 w450_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_5 : List Int := [-1,-6,-1,-6,-1,-6,-1,-1,6,1,6,1]
private theorem k450_5 : ClosedSkeleton12 w450_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w450_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_5 28 (by decide +kernel))
private def w450_6 : List Int := [-6,1,6,6,-1,-6,-1,-1,6,1,6,1]
private theorem k450_6 : ClosedSkeleton12 w450_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_7 : List Int := [1,6,1,6,1,-6,-1,-1,6,1,6,1]
private theorem k450_7 : ClosedSkeleton12 w450_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_8 : List Int := [6,1,6,6,1,-6,-1,-1,6,1,6,1]
private theorem k450_8 : ClosedSkeleton12 w450_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_9 : List Int := [-1,-6,-6,-1,-6,-6,-1,-1,6,1,6,1]
private theorem k450_9 : ClosedSkeleton12 w450_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w450_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_9 28 (by decide +kernel))
private def w450_10 : List Int := [-6,-1,6,6,-1,6,-1,-1,6,1,6,1]
private theorem k450_10 : ClosedSkeleton12 w450_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_11 : List Int := [1,1,6,1,1,6,-1,-1,6,1,6,1]
private theorem k450_11 : ClosedSkeleton12 w450_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_12 : List Int := [-1,6,1,-6,1,6,-1,-1,6,1,6,1]
private theorem k450_12 : ClosedSkeleton12 w450_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_13 : List Int := [-1,6,1,6,1,6,-1,-1,6,1,6,1]
private theorem k450_13 : ClosedSkeleton12 w450_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 28 (by decide +kernel))
def bucket450 : List (List Int) := [w450_0,w450_1,w450_2,w450_3,w450_4,w450_5,w450_6,w450_7,w450_8,w450_9,w450_10,w450_11,w450_12,w450_13]
private theorem cov450 : dfaShardWords suffix450 6 = bucket450 := by decide +kernel
theorem close450 (v : List Int) (hv : v ∈ dfaShardWords suffix450 6) : ClosedSkeleton12 v := by
  rw [cov450] at hv
  simp only [bucket450,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k450_0
  · exact hv.symm ▸ k450_1
  · exact hv.symm ▸ k450_2
  · exact hv.symm ▸ k450_3
  · exact hv.symm ▸ k450_4
  · exact hv.symm ▸ k450_5
  · exact hv.symm ▸ k450_6
  · exact hv.symm ▸ k450_7
  · exact hv.symm ▸ k450_8
  · exact hv.symm ▸ k450_9
  · exact hv.symm ▸ k450_10
  · exact hv.symm ▸ k450_11
  · exact hv.symm ▸ k450_12
  · exact hv.symm ▸ k450_13
#print axioms close450
end AK3.Cost13.Batch
