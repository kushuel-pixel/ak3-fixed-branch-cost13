import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix682 : List Int := [1,6,1,1,-6,-6]
private def w682_0 : List Int := [6,6,6,6,1,1,1,6,1,1,-6,-6]
private theorem k682_0 : ClosedSkeleton12 w682_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_1 : List Int := [1,6,-1,-1,-6,1,1,6,1,1,-6,-6]
private theorem k682_1 : ClosedSkeleton12 w682_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_2 : List Int := [-6,1,-6,1,6,1,1,6,1,1,-6,-6]
private theorem k682_2 : ClosedSkeleton12 w682_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_3 : List Int := [6,-1,-1,-1,-1,-6,1,6,1,1,-6,-6]
private theorem k682_3 : ClosedSkeleton12 w682_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_3 28 (by decide +kernel))
private def w682_4 : List Int := [-1,-6,1,-6,-1,-6,1,6,1,1,-6,-6]
private theorem k682_4 : ClosedSkeleton12 w682_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_4 28 (by decide +kernel))
private def w682_5 : List Int := [1,6,1,-6,1,-6,1,6,1,1,-6,-6]
private theorem k682_5 : ClosedSkeleton12 w682_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_6 : List Int := [-6,-6,1,1,-6,-6,1,6,1,1,-6,-6]
private theorem k682_6 : ClosedSkeleton12 w682_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_7 : List Int := [6,1,1,-6,-6,-6,1,6,1,1,-6,-6]
private theorem k682_7 : ClosedSkeleton12 w682_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_8 : List Int := [6,-1,-1,-1,-1,6,1,6,1,1,-6,-6]
private theorem k682_8 : ClosedSkeleton12 w682_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 28 (by decide +kernel))
private def w682_9 : List Int := [-1,-6,1,-6,-1,6,1,6,1,1,-6,-6]
private theorem k682_9 : ClosedSkeleton12 w682_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_10 : List Int := [1,6,1,-6,1,6,1,6,1,1,-6,-6]
private theorem k682_10 : ClosedSkeleton12 w682_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_11 : List Int := [-6,-6,1,1,6,6,1,6,1,1,-6,-6]
private theorem k682_11 : ClosedSkeleton12 w682_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_11 28 (by decide +kernel))
private def w682_12 : List Int := [6,1,1,6,6,6,1,6,1,1,-6,-6]
private theorem k682_12 : ClosedSkeleton12 w682_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_12 28 (by decide +kernel))
def bucket682 : List (List Int) := [w682_0,w682_1,w682_2,w682_3,w682_4,w682_5,w682_6,w682_7,w682_8,w682_9,w682_10,w682_11,w682_12]
private theorem cov682 : dfaShardWords suffix682 6 = bucket682 := by decide +kernel
theorem close682 (v : List Int) (hv : v ∈ dfaShardWords suffix682 6) : ClosedSkeleton12 v := by
  rw [cov682] at hv
  simp only [bucket682,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k682_0
  · exact hv.symm ▸ k682_1
  · exact hv.symm ▸ k682_2
  · exact hv.symm ▸ k682_3
  · exact hv.symm ▸ k682_4
  · exact hv.symm ▸ k682_5
  · exact hv.symm ▸ k682_6
  · exact hv.symm ▸ k682_7
  · exact hv.symm ▸ k682_8
  · exact hv.symm ▸ k682_9
  · exact hv.symm ▸ k682_10
  · exact hv.symm ▸ k682_11
  · exact hv.symm ▸ k682_12
#print axioms close682
end AK3.Cost13.Batch
