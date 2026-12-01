import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix755 : List Int := [6,6,6,-1,-1,6]
private def w755_0 : List Int := [-1,-6,-1,-1,-1,-1,6,6,6,-1,-1,6]
private theorem k755_0 : ClosedSkeleton12 w755_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w755_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_0 28 (by decide +kernel))
private def w755_1 : List Int := [-1,-1,-1,-6,-1,-1,6,6,6,-1,-1,6]
private theorem k755_1 : ClosedSkeleton12 w755_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w755_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_1 28 (by decide +kernel))
private def w755_2 : List Int := [1,1,1,-6,-1,-1,6,6,6,-1,-1,6]
private theorem k755_2 : ClosedSkeleton12 w755_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_3 : List Int := [-6,-6,-6,-1,-6,-1,6,6,6,-1,-1,6]
private theorem k755_3 : ClosedSkeleton12 w755_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_4 : List Int := [6,6,6,-1,-6,-1,6,6,6,-1,-1,6]
private theorem k755_4 : ClosedSkeleton12 w755_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_5 : List Int := [-6,-1,-6,-6,-6,-1,6,6,6,-1,-1,6]
private theorem k755_5 : ClosedSkeleton12 w755_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_6 : List Int := [-6,-1,6,6,6,-1,6,6,6,-1,-1,6]
private theorem k755_6 : ClosedSkeleton12 w755_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_7 : List Int := [6,-1,-1,-1,6,1,6,6,6,-1,-1,6]
private theorem k755_7 : ClosedSkeleton12 w755_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_8 : List Int := [6,1,1,1,6,1,6,6,6,-1,-1,6]
private theorem k755_8 : ClosedSkeleton12 w755_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_9 : List Int := [6,-1,-1,-6,-1,6,6,6,6,-1,-1,6]
private theorem k755_9 : ClosedSkeleton12 w755_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_10 : List Int := [-6,1,6,-1,6,6,6,6,6,-1,-1,6]
private theorem k755_10 : ClosedSkeleton12 w755_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_11 : List Int := [-6,1,6,1,6,6,6,6,6,-1,-1,6]
private theorem k755_11 : ClosedSkeleton12 w755_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w755_12 : List Int := [6,6,1,6,6,6,6,6,6,-1,-1,6]
private theorem k755_12 : ClosedSkeleton12 w755_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w755_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w755_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w755_12 28 (by decide +kernel))
def bucket755 : List (List Int) := [w755_0,w755_1,w755_2,w755_3,w755_4,w755_5,w755_6,w755_7,w755_8,w755_9,w755_10,w755_11,w755_12]
private theorem cov755 : dfaShardWords suffix755 6 = bucket755 := by decide +kernel
theorem close755 (v : List Int) (hv : v ∈ dfaShardWords suffix755 6) : ClosedSkeleton12 v := by
  rw [cov755] at hv
  simp only [bucket755,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k755_0
  · exact hv.symm ▸ k755_1
  · exact hv.symm ▸ k755_2
  · exact hv.symm ▸ k755_3
  · exact hv.symm ▸ k755_4
  · exact hv.symm ▸ k755_5
  · exact hv.symm ▸ k755_6
  · exact hv.symm ▸ k755_7
  · exact hv.symm ▸ k755_8
  · exact hv.symm ▸ k755_9
  · exact hv.symm ▸ k755_10
  · exact hv.symm ▸ k755_11
  · exact hv.symm ▸ k755_12
#print axioms close755
end AK3.Cost13.Batch
