import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix870 : List Int := [-1,6,-1,6,1,6]
private def w870_0 : List Int := [1,6,-1,-1,-1,-1,-1,6,-1,6,1,6]
private theorem k870_0 : ClosedSkeleton12 w870_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_1 : List Int := [-6,-6,1,6,-1,-1,-1,6,-1,6,1,6]
private theorem k870_1 : ClosedSkeleton12 w870_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,6,-1,6,1,6]
private theorem k870_2 : ClosedSkeleton12 w870_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w870_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_2 28 (by decide +kernel))
private def w870_3 : List Int := [-1,-1,-6,1,-6,-1,-1,6,-1,6,1,6]
private theorem k870_3 : ClosedSkeleton12 w870_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_4 : List Int := [-6,-6,-6,1,6,-1,-1,6,-1,6,1,6]
private theorem k870_4 : ClosedSkeleton12 w870_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_5 : List Int := [6,6,6,1,6,-1,-1,6,-1,6,1,6]
private theorem k870_5 : ClosedSkeleton12 w870_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_6 : List Int := [1,-6,-1,6,6,-1,-1,6,-1,6,1,6]
private theorem k870_6 : ClosedSkeleton12 w870_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_7 : List Int := [1,-6,1,6,6,-1,-1,6,-1,6,1,6]
private theorem k870_7 : ClosedSkeleton12 w870_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,6,-1,6,1,6]
private theorem k870_8 : ClosedSkeleton12 w870_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_9 : List Int := [6,-1,-1,-6,1,-6,-1,6,-1,6,1,6]
private theorem k870_9 : ClosedSkeleton12 w870_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,6,-1,6,1,6]
private theorem k870_10 : ClosedSkeleton12 w870_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_11 : List Int := [-1,6,1,1,-6,-6,-1,6,-1,6,1,6]
private theorem k870_11 : ClosedSkeleton12 w870_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_12 : List Int := [-6,1,1,-6,-1,6,-1,6,-1,6,1,6]
private theorem k870_12 : ClosedSkeleton12 w870_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_13 : List Int := [1,1,-6,-6,-1,6,-1,6,-1,6,1,6]
private theorem k870_13 : ClosedSkeleton12 w870_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w870_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 28 (by decide +kernel))
private def w870_14 : List Int := [-1,-6,-6,1,1,6,-1,6,-1,6,1,6]
private theorem k870_14 : ClosedSkeleton12 w870_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_15 : List Int := [-6,1,-6,-1,6,6,-1,6,-1,6,1,6]
private theorem k870_15 : ClosedSkeleton12 w870_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_16 : List Int := [6,1,-6,1,6,6,-1,6,-1,6,1,6]
private theorem k870_16 : ClosedSkeleton12 w870_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w870_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_16 28 (by decide +kernel))
def bucket870 : List (List Int) := [w870_0,w870_1,w870_2,w870_3,w870_4,w870_5,w870_6,w870_7,w870_8,w870_9,w870_10,w870_11,w870_12,w870_13,w870_14,w870_15,w870_16]
private theorem cov870 : dfaShardWords suffix870 6 = bucket870 := by decide +kernel
theorem close870 (v : List Int) (hv : v ∈ dfaShardWords suffix870 6) : ClosedSkeleton12 v := by
  rw [cov870] at hv
  simp only [bucket870,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k870_0
  · exact hv.symm ▸ k870_1
  · exact hv.symm ▸ k870_2
  · exact hv.symm ▸ k870_3
  · exact hv.symm ▸ k870_4
  · exact hv.symm ▸ k870_5
  · exact hv.symm ▸ k870_6
  · exact hv.symm ▸ k870_7
  · exact hv.symm ▸ k870_8
  · exact hv.symm ▸ k870_9
  · exact hv.symm ▸ k870_10
  · exact hv.symm ▸ k870_11
  · exact hv.symm ▸ k870_12
  · exact hv.symm ▸ k870_13
  · exact hv.symm ▸ k870_14
  · exact hv.symm ▸ k870_15
  · exact hv.symm ▸ k870_16
#print axioms close870
end AK3.Cost13.Batch
