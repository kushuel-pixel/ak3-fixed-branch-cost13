import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix151 : List Int := [1,6,1,-6,-6,-1]
private def w151_0 : List Int := [-6,1,1,-6,1,1,1,6,1,-6,-6,-1]
private theorem k151_0 : ClosedSkeleton12 w151_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_1 : List Int := [1,1,-6,-6,1,1,1,6,1,-6,-6,-1]
private theorem k151_1 : ClosedSkeleton12 w151_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_2 : List Int := [-1,6,-1,-1,-6,1,1,6,1,-6,-6,-1]
private theorem k151_2 : ClosedSkeleton12 w151_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_2 28 (by decide +kernel))
private def w151_3 : List Int := [-6,-1,-6,1,-6,1,1,6,1,-6,-6,-1]
private theorem k151_3 : ClosedSkeleton12 w151_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_4 : List Int := [-1,6,-1,-1,6,1,1,6,1,-6,-6,-1]
private theorem k151_4 : ClosedSkeleton12 w151_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_4 28 (by decide +kernel))
private def w151_5 : List Int := [-6,-1,-6,1,6,1,1,6,1,-6,-6,-1]
private theorem k151_5 : ClosedSkeleton12 w151_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_6 : List Int := [1,-6,-1,-6,-1,-6,1,6,1,-6,-6,-1]
private theorem k151_6 : ClosedSkeleton12 w151_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_7 : List Int := [1,-6,1,-6,-1,-6,1,6,1,-6,-6,-1]
private theorem k151_7 : ClosedSkeleton12 w151_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_7 28 (by decide +kernel))
private def w151_8 : List Int := [-1,-1,6,1,1,-6,1,6,1,-6,-6,-1]
private theorem k151_8 : ClosedSkeleton12 w151_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_9 : List Int := [6,1,-6,-6,1,-6,1,6,1,-6,-6,-1]
private theorem k151_9 : ClosedSkeleton12 w151_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_10 : List Int := [-1,-6,-1,-6,-1,6,1,6,1,-6,-6,-1]
private theorem k151_10 : ClosedSkeleton12 w151_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_11 : List Int := [-6,1,6,6,-1,6,1,6,1,-6,-6,-1]
private theorem k151_11 : ClosedSkeleton12 w151_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_12 : List Int := [1,6,1,6,1,6,1,6,1,-6,-6,-1]
private theorem k151_12 : ClosedSkeleton12 w151_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_13 : List Int := [6,1,6,6,1,6,1,6,1,-6,-6,-1]
private theorem k151_13 : ClosedSkeleton12 w151_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_13 28 (by decide +kernel))
private def w151_14 : List Int := [1,-6,-6,-1,6,6,1,6,1,-6,-6,-1]
private theorem k151_14 : ClosedSkeleton12 w151_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_14 28 (by decide +kernel))
def bucket151 : List (List Int) := [w151_0,w151_1,w151_2,w151_3,w151_4,w151_5,w151_6,w151_7,w151_8,w151_9,w151_10,w151_11,w151_12,w151_13,w151_14]
private theorem cov151 : dfaShardWords suffix151 6 = bucket151 := by decide +kernel
theorem close151 (v : List Int) (hv : v ∈ dfaShardWords suffix151 6) : ClosedSkeleton12 v := by
  rw [cov151] at hv
  simp only [bucket151,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k151_0
  · exact hv.symm ▸ k151_1
  · exact hv.symm ▸ k151_2
  · exact hv.symm ▸ k151_3
  · exact hv.symm ▸ k151_4
  · exact hv.symm ▸ k151_5
  · exact hv.symm ▸ k151_6
  · exact hv.symm ▸ k151_7
  · exact hv.symm ▸ k151_8
  · exact hv.symm ▸ k151_9
  · exact hv.symm ▸ k151_10
  · exact hv.symm ▸ k151_11
  · exact hv.symm ▸ k151_12
  · exact hv.symm ▸ k151_13
  · exact hv.symm ▸ k151_14
#print axioms close151
end AK3.Cost13.Batch
