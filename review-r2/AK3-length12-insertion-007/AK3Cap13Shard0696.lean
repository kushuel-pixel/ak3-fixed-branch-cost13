import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix696 : List Int := [1,1,6,1,-6,-6]
private def w696_0 : List Int := [-1,6,-1,-6,1,1,1,1,6,1,-6,-6]
private theorem k696_0 : ClosedSkeleton12 w696_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_1 : List Int := [1,6,-1,6,1,1,1,1,6,1,-6,-6]
private theorem k696_1 : ClosedSkeleton12 w696_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_2 : List Int := [6,6,-1,-1,-6,1,1,1,6,1,-6,-6]
private theorem k696_2 : ClosedSkeleton12 w696_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_3 : List Int := [-1,6,6,-1,-6,1,1,1,6,1,-6,-6]
private theorem k696_3 : ClosedSkeleton12 w696_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_4 : List Int := [-6,-1,-1,6,6,1,1,1,6,1,-6,-6]
private theorem k696_4 : ClosedSkeleton12 w696_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_5 : List Int := [-6,-6,-1,-6,-1,-6,1,1,6,1,-6,-6]
private theorem k696_5 : ClosedSkeleton12 w696_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w696_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_5 28 (by decide +kernel))
private def w696_6 : List Int := [-6,-6,-1,6,-1,-6,1,1,6,1,-6,-6]
private theorem k696_6 : ClosedSkeleton12 w696_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_7 : List Int := [6,-1,-6,1,1,-6,1,1,6,1,-6,-6]
private theorem k696_7 : ClosedSkeleton12 w696_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_7 28 (by decide +kernel))
private def w696_8 : List Int := [6,-1,6,1,1,-6,1,1,6,1,-6,-6]
private theorem k696_8 : ClosedSkeleton12 w696_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_9 : List Int := [-1,-1,-1,6,1,-6,1,1,6,1,-6,-6]
private theorem k696_9 : ClosedSkeleton12 w696_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_10 : List Int := [1,1,1,6,1,-6,1,1,6,1,-6,-6]
private theorem k696_10 : ClosedSkeleton12 w696_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_11 : List Int := [-1,-1,6,1,-6,-6,1,1,6,1,-6,-6]
private theorem k696_11 : ClosedSkeleton12 w696_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w696_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_11 28 (by decide +kernel))
private def w696_12 : List Int := [6,1,-6,-6,-6,-6,1,1,6,1,-6,-6]
private theorem k696_12 : ClosedSkeleton12 w696_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket696 : List (List Int) := [w696_0,w696_1,w696_2,w696_3,w696_4,w696_5,w696_6,w696_7,w696_8,w696_9,w696_10,w696_11,w696_12]
private theorem cov696 : dfaShardWords suffix696 6 = bucket696 := by decide +kernel
theorem close696 (v : List Int) (hv : v ∈ dfaShardWords suffix696 6) : ClosedSkeleton12 v := by
  rw [cov696] at hv
  simp only [bucket696,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k696_0
  · exact hv.symm ▸ k696_1
  · exact hv.symm ▸ k696_2
  · exact hv.symm ▸ k696_3
  · exact hv.symm ▸ k696_4
  · exact hv.symm ▸ k696_5
  · exact hv.symm ▸ k696_6
  · exact hv.symm ▸ k696_7
  · exact hv.symm ▸ k696_8
  · exact hv.symm ▸ k696_9
  · exact hv.symm ▸ k696_10
  · exact hv.symm ▸ k696_11
  · exact hv.symm ▸ k696_12
#print axioms close696
end AK3.Cost13.Batch
