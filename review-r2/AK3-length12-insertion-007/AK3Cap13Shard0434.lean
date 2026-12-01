import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix434 : List Int := [6,1,1,1,6,1]
private def w434_0 : List Int := [1,-6,-6,-1,-1,-1,6,1,1,1,6,1]
private theorem k434_0 : ClosedSkeleton12 w434_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_1 : List Int := [-6,1,-6,1,-6,-1,6,1,1,1,6,1]
private theorem k434_1 : ClosedSkeleton12 w434_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_2 : List Int := [-6,-6,1,-6,-6,-1,6,1,1,1,6,1]
private theorem k434_2 : ClosedSkeleton12 w434_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_3 : List Int := [6,-1,-6,-1,6,-1,6,1,1,1,6,1]
private theorem k434_3 : ClosedSkeleton12 w434_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_3 28 (by decide +kernel))
private def w434_4 : List Int := [6,-1,6,-1,6,-1,6,1,1,1,6,1]
private theorem k434_4 : ClosedSkeleton12 w434_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_5 : List Int := [1,-6,-6,1,1,1,6,1,1,1,6,1]
private theorem k434_5 : ClosedSkeleton12 w434_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_5 28 (by decide +kernel))
private def w434_6 : List Int := [6,-1,-1,6,1,1,6,1,1,1,6,1]
private theorem k434_6 : ClosedSkeleton12 w434_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_7 : List Int := [-6,1,-6,-1,-6,1,6,1,1,1,6,1]
private theorem k434_7 : ClosedSkeleton12 w434_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_8 : List Int := [6,1,-6,1,-6,1,6,1,1,1,6,1]
private theorem k434_8 : ClosedSkeleton12 w434_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_9 : List Int := [-6,-1,-6,-1,6,1,6,1,1,1,6,1]
private theorem k434_9 : ClosedSkeleton12 w434_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_10 : List Int := [-1,6,1,1,6,1,6,1,1,1,6,1]
private theorem k434_10 : ClosedSkeleton12 w434_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_11 : List Int := [-6,-6,-6,-1,-1,6,6,1,1,1,6,1]
private theorem k434_11 : ClosedSkeleton12 w434_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_11 28 (by decide +kernel))
private def w434_12 : List Int := [6,6,6,-1,-1,6,6,1,1,1,6,1]
private theorem k434_12 : ClosedSkeleton12 w434_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_12 28 (by decide +kernel))
private def w434_13 : List Int := [-6,-1,-6,-6,-1,6,6,1,1,1,6,1]
private theorem k434_13 : ClosedSkeleton12 w434_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_14 : List Int := [-1,-6,1,6,1,6,6,1,1,1,6,1]
private theorem k434_14 : ClosedSkeleton12 w434_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_15 : List Int := [1,6,6,-1,6,6,6,1,1,1,6,1]
private theorem k434_15 : ClosedSkeleton12 w434_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w434_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w434_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w434_15 28 (by decide +kernel))
private def w434_16 : List Int := [1,6,6,1,6,6,6,1,1,1,6,1]
private theorem k434_16 : ClosedSkeleton12 w434_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w434_17 : List Int := [-1,-1,6,6,6,6,6,1,1,1,6,1]
private theorem k434_17 : ClosedSkeleton12 w434_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket434 : List (List Int) := [w434_0,w434_1,w434_2,w434_3,w434_4,w434_5,w434_6,w434_7,w434_8,w434_9,w434_10,w434_11,w434_12,w434_13,w434_14,w434_15,w434_16,w434_17]
private theorem cov434 : dfaShardWords suffix434 6 = bucket434 := by decide +kernel
theorem close434 (v : List Int) (hv : v ∈ dfaShardWords suffix434 6) : ClosedSkeleton12 v := by
  rw [cov434] at hv
  simp only [bucket434,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k434_0
  · exact hv.symm ▸ k434_1
  · exact hv.symm ▸ k434_2
  · exact hv.symm ▸ k434_3
  · exact hv.symm ▸ k434_4
  · exact hv.symm ▸ k434_5
  · exact hv.symm ▸ k434_6
  · exact hv.symm ▸ k434_7
  · exact hv.symm ▸ k434_8
  · exact hv.symm ▸ k434_9
  · exact hv.symm ▸ k434_10
  · exact hv.symm ▸ k434_11
  · exact hv.symm ▸ k434_12
  · exact hv.symm ▸ k434_13
  · exact hv.symm ▸ k434_14
  · exact hv.symm ▸ k434_15
  · exact hv.symm ▸ k434_16
  · exact hv.symm ▸ k434_17
#print axioms close434
end AK3.Cost13.Batch
