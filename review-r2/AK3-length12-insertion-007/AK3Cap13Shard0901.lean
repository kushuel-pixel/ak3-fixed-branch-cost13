import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix901 : List Int := [-6,-1,-6,-1,6,6]
private def w901_0 : List Int := [6,-1,-1,6,-1,-1,-6,-1,-6,-1,6,6]
private theorem k901_0 : ClosedSkeleton12 w901_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-1,-6,-1,6,6]
private theorem k901_1 : ClosedSkeleton12 w901_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_2 : List Int := [1,-6,1,1,-6,-1,-6,-1,-6,-1,6,6]
private theorem k901_2 : ClosedSkeleton12 w901_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_3 : List Int := [-6,-1,6,-1,6,-1,-6,-1,-6,-1,6,6]
private theorem k901_3 : ClosedSkeleton12 w901_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w901_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 28 (by decide +kernel))
private def w901_4 : List Int := [1,6,6,6,6,-1,-6,-1,-6,-1,6,6]
private theorem k901_4 : ClosedSkeleton12 w901_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_5 : List Int := [-1,-1,-6,-6,1,1,-6,-1,-6,-1,6,6]
private theorem k901_5 : ClosedSkeleton12 w901_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_6 : List Int := [-6,1,-6,1,-6,1,-6,-1,-6,-1,6,6]
private theorem k901_6 : ClosedSkeleton12 w901_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_6 28 (by decide +kernel))
private def w901_7 : List Int := [-6,-6,1,-6,-6,1,-6,-1,-6,-1,6,6]
private theorem k901_7 : ClosedSkeleton12 w901_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w901_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_7 28 (by decide +kernel))
private def w901_8 : List Int := [6,-1,-6,-1,6,1,-6,-1,-6,-1,6,6]
private theorem k901_8 : ClosedSkeleton12 w901_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_9 : List Int := [6,-1,6,-1,6,1,-6,-1,-6,-1,6,6]
private theorem k901_9 : ClosedSkeleton12 w901_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-1,-6,-1,6,6]
private theorem k901_10 : ClosedSkeleton12 w901_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_11 : List Int := [-6,1,6,6,-1,-6,-6,-1,-6,-1,6,6]
private theorem k901_11 : ClosedSkeleton12 w901_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_12 : List Int := [1,6,1,6,1,-6,-6,-1,-6,-1,6,6]
private theorem k901_12 : ClosedSkeleton12 w901_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_13 : List Int := [6,1,6,6,1,-6,-6,-1,-6,-1,6,6]
private theorem k901_13 : ClosedSkeleton12 w901_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-1,-6,-1,6,6]
private theorem k901_14 : ClosedSkeleton12 w901_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w901_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_14 28 (by decide +kernel))
def bucket901 : List (List Int) := [w901_0,w901_1,w901_2,w901_3,w901_4,w901_5,w901_6,w901_7,w901_8,w901_9,w901_10,w901_11,w901_12,w901_13,w901_14]
private theorem cov901 : dfaShardWords suffix901 6 = bucket901 := by decide +kernel
theorem close901 (v : List Int) (hv : v ∈ dfaShardWords suffix901 6) : ClosedSkeleton12 v := by
  rw [cov901] at hv
  simp only [bucket901,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k901_0
  · exact hv.symm ▸ k901_1
  · exact hv.symm ▸ k901_2
  · exact hv.symm ▸ k901_3
  · exact hv.symm ▸ k901_4
  · exact hv.symm ▸ k901_5
  · exact hv.symm ▸ k901_6
  · exact hv.symm ▸ k901_7
  · exact hv.symm ▸ k901_8
  · exact hv.symm ▸ k901_9
  · exact hv.symm ▸ k901_10
  · exact hv.symm ▸ k901_11
  · exact hv.symm ▸ k901_12
  · exact hv.symm ▸ k901_13
  · exact hv.symm ▸ k901_14
#print axioms close901
end AK3.Cost13.Batch
