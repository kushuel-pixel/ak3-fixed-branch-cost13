import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix98 : List Int := [-6,-6,-6,-1,-6,-1]
private def w98_0 : List Int := [6,6,6,6,-1,-1,-6,-6,-6,-1,-6,-1]
private theorem k98_0 : ClosedSkeleton12 w98_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w98_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_0 28 (by decide +kernel))
private def w98_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-6,-6,-1,-6,-1]
private theorem k98_1 : ClosedSkeleton12 w98_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_2 : List Int := [-6,-6,-1,6,6,-1,-6,-6,-6,-1,-6,-1]
private theorem k98_2 : ClosedSkeleton12 w98_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_3 : List Int := [-6,-6,1,1,1,1,-6,-6,-6,-1,-6,-1]
private theorem k98_3 : ClosedSkeleton12 w98_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_4 : List Int := [6,1,1,-6,1,1,-6,-6,-6,-1,-6,-1]
private theorem k98_4 : ClosedSkeleton12 w98_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 28 (by decide +kernel))
private def w98_5 : List Int := [6,1,1,6,1,1,-6,-6,-6,-1,-6,-1]
private theorem k98_5 : ClosedSkeleton12 w98_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_6 : ClosedSkeleton12 w98_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_7 : ClosedSkeleton12 w98_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_7 28 (by decide +kernel))
private def w98_8 : List Int := [1,1,1,-6,-6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_8 : ClosedSkeleton12 w98_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w98_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 28 (by decide +kernel))
private def w98_9 : List Int := [-6,-1,6,1,6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_9 : ClosedSkeleton12 w98_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_9 28 (by decide +kernel))
private def w98_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_10 : ClosedSkeleton12 w98_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_11 : List Int := [-1,6,-1,6,-1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_11 : ClosedSkeleton12 w98_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_12 : List Int := [1,-6,-1,-6,1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_12 : ClosedSkeleton12 w98_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_13 : List Int := [1,-6,1,-6,1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_13 : ClosedSkeleton12 w98_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_14 : ClosedSkeleton12 w98_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket98 : List (List Int) := [w98_0,w98_1,w98_2,w98_3,w98_4,w98_5,w98_6,w98_7,w98_8,w98_9,w98_10,w98_11,w98_12,w98_13,w98_14]
private theorem cov98 : dfaShardWords suffix98 6 = bucket98 := by decide +kernel
theorem close98 (v : List Int) (hv : v ∈ dfaShardWords suffix98 6) : ClosedSkeleton12 v := by
  rw [cov98] at hv
  simp only [bucket98,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k98_0
  · exact hv.symm ▸ k98_1
  · exact hv.symm ▸ k98_2
  · exact hv.symm ▸ k98_3
  · exact hv.symm ▸ k98_4
  · exact hv.symm ▸ k98_5
  · exact hv.symm ▸ k98_6
  · exact hv.symm ▸ k98_7
  · exact hv.symm ▸ k98_8
  · exact hv.symm ▸ k98_9
  · exact hv.symm ▸ k98_10
  · exact hv.symm ▸ k98_11
  · exact hv.symm ▸ k98_12
  · exact hv.symm ▸ k98_13
  · exact hv.symm ▸ k98_14
#print axioms close98
end AK3.Cost13.Batch
