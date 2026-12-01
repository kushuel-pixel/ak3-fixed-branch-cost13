import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix102 : List Int := [1,1,6,-1,-6,-1]
private def w102_0 : List Int := [-6,-1,-1,-6,1,1,1,1,6,-1,-6,-1]
private theorem k102_0 : ClosedSkeleton12 w102_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_1 : List Int := [6,-1,-6,-1,-6,1,1,1,6,-1,-6,-1]
private theorem k102_1 : ClosedSkeleton12 w102_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_2 : List Int := [6,-1,6,-1,-6,1,1,1,6,-1,-6,-1]
private theorem k102_2 : ClosedSkeleton12 w102_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_3 : List Int := [1,6,-1,-1,6,1,1,1,6,-1,-6,-1]
private theorem k102_3 : ClosedSkeleton12 w102_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w102_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w102_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_3 28 (by decide +kernel))
private def w102_4 : List Int := [-6,-6,1,6,6,1,1,1,6,-1,-6,-1]
private theorem k102_4 : ClosedSkeleton12 w102_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_5 : List Int := [-6,-1,6,6,-1,-6,1,1,6,-1,-6,-1]
private theorem k102_5 : ClosedSkeleton12 w102_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_6 : List Int := [1,1,6,1,1,-6,1,1,6,-1,-6,-1]
private theorem k102_6 : ClosedSkeleton12 w102_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_7 : List Int := [-1,6,1,-6,1,-6,1,1,6,-1,-6,-1]
private theorem k102_7 : ClosedSkeleton12 w102_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_8 : List Int := [-1,6,1,6,1,-6,1,1,6,-1,-6,-1]
private theorem k102_8 : ClosedSkeleton12 w102_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w102_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 28 (by decide +kernel))
private def w102_9 : List Int := [1,-6,-6,-1,-6,-6,1,1,6,-1,-6,-1]
private theorem k102_9 : ClosedSkeleton12 w102_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w102_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 28 (by decide +kernel))
private def w102_10 : List Int := [1,-6,-1,-6,-1,6,1,1,6,-1,-6,-1]
private theorem k102_10 : ClosedSkeleton12 w102_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_11 : List Int := [1,-6,1,-6,-1,6,1,1,6,-1,-6,-1]
private theorem k102_11 : ClosedSkeleton12 w102_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_12 : List Int := [-1,-1,6,1,1,6,1,1,6,-1,-6,-1]
private theorem k102_12 : ClosedSkeleton12 w102_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_13 : List Int := [6,1,-6,-6,1,6,1,1,6,-1,-6,-1]
private theorem k102_13 : ClosedSkeleton12 w102_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_14 : List Int := [-1,-6,-6,-1,6,6,1,1,6,-1,-6,-1]
private theorem k102_14 : ClosedSkeleton12 w102_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w102_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w102_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_14 28 (by decide +kernel))
def bucket102 : List (List Int) := [w102_0,w102_1,w102_2,w102_3,w102_4,w102_5,w102_6,w102_7,w102_8,w102_9,w102_10,w102_11,w102_12,w102_13,w102_14]
private theorem cov102 : dfaShardWords suffix102 6 = bucket102 := by decide +kernel
theorem close102 (v : List Int) (hv : v ∈ dfaShardWords suffix102 6) : ClosedSkeleton12 v := by
  rw [cov102] at hv
  simp only [bucket102,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k102_0
  · exact hv.symm ▸ k102_1
  · exact hv.symm ▸ k102_2
  · exact hv.symm ▸ k102_3
  · exact hv.symm ▸ k102_4
  · exact hv.symm ▸ k102_5
  · exact hv.symm ▸ k102_6
  · exact hv.symm ▸ k102_7
  · exact hv.symm ▸ k102_8
  · exact hv.symm ▸ k102_9
  · exact hv.symm ▸ k102_10
  · exact hv.symm ▸ k102_11
  · exact hv.symm ▸ k102_12
  · exact hv.symm ▸ k102_13
  · exact hv.symm ▸ k102_14
#print axioms close102
end AK3.Cost13.Batch
