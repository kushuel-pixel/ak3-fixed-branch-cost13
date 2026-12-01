import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix854 : List Int := [6,6,1,-6,1,6]
private def w854_0 : List Int := [-1,6,-1,-6,-1,-1,6,6,1,-6,1,6]
private theorem k854_0 : ClosedSkeleton12 w854_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w854_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_0 28 (by decide +kernel))
private def w854_1 : List Int := [1,6,-1,6,-1,-1,6,6,1,-6,1,6]
private theorem k854_1 : ClosedSkeleton12 w854_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_1 28 (by decide +kernel))
private def w854_2 : List Int := [-6,-6,-1,-1,-6,-1,6,6,1,-6,1,6]
private theorem k854_2 : ClosedSkeleton12 w854_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_3 : List Int := [1,-6,-6,1,6,-1,6,6,1,-6,1,6]
private theorem k854_3 : ClosedSkeleton12 w854_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_3 28 (by decide +kernel))
private def w854_4 : List Int := [6,-1,-1,6,6,-1,6,6,1,-6,1,6]
private theorem k854_4 : ClosedSkeleton12 w854_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_5 : List Int := [1,6,1,6,1,1,6,6,1,-6,1,6]
private theorem k854_5 : ClosedSkeleton12 w854_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w854_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_5 28 (by decide +kernel))
private def w854_6 : List Int := [6,1,6,6,1,1,6,6,1,-6,1,6]
private theorem k854_6 : ClosedSkeleton12 w854_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_7 : List Int := [-1,-6,-6,-1,-6,1,6,6,1,-6,1,6]
private theorem k854_7 : ClosedSkeleton12 w854_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w854_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_7 28 (by decide +kernel))
private def w854_8 : List Int := [1,-6,-6,-1,6,1,6,6,1,-6,1,6]
private theorem k854_8 : ClosedSkeleton12 w854_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_9 : List Int := [-6,1,6,-1,-1,6,6,6,1,-6,1,6]
private theorem k854_9 : ClosedSkeleton12 w854_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_10 : List Int := [6,6,1,6,-1,6,6,6,1,-6,1,6]
private theorem k854_10 : ClosedSkeleton12 w854_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_11 : List Int := [-6,1,6,1,1,6,6,6,1,-6,1,6]
private theorem k854_11 : ClosedSkeleton12 w854_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_12 : List Int := [6,6,1,6,1,6,6,6,1,-6,1,6]
private theorem k854_12 : ClosedSkeleton12 w854_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_12 28 (by decide +kernel))
private def w854_13 : List Int := [1,1,-6,-1,6,6,6,6,1,-6,1,6]
private theorem k854_13 : ClosedSkeleton12 w854_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket854 : List (List Int) := [w854_0,w854_1,w854_2,w854_3,w854_4,w854_5,w854_6,w854_7,w854_8,w854_9,w854_10,w854_11,w854_12,w854_13]
private theorem cov854 : dfaShardWords suffix854 6 = bucket854 := by decide +kernel
theorem close854 (v : List Int) (hv : v ∈ dfaShardWords suffix854 6) : ClosedSkeleton12 v := by
  rw [cov854] at hv
  simp only [bucket854,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k854_0
  · exact hv.symm ▸ k854_1
  · exact hv.symm ▸ k854_2
  · exact hv.symm ▸ k854_3
  · exact hv.symm ▸ k854_4
  · exact hv.symm ▸ k854_5
  · exact hv.symm ▸ k854_6
  · exact hv.symm ▸ k854_7
  · exact hv.symm ▸ k854_8
  · exact hv.symm ▸ k854_9
  · exact hv.symm ▸ k854_10
  · exact hv.symm ▸ k854_11
  · exact hv.symm ▸ k854_12
  · exact hv.symm ▸ k854_13
#print axioms close854
end AK3.Cost13.Batch
