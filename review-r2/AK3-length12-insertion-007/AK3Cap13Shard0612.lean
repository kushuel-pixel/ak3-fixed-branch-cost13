import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix612 : List Int := [-1,-1,-6,-6,1,-6]
private def w612_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,-1,-6,-6,1,-6]
private theorem k612_0 : ClosedSkeleton12 w612_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_1 : ClosedSkeleton12 w612_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_2 : List Int := [-1,6,1,1,-6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_2 : ClosedSkeleton12 w612_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_3 : List Int := [1,6,1,1,6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_3 : ClosedSkeleton12 w612_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_4 : List Int := [6,1,6,1,6,-1,-1,-1,-6,-6,1,-6]
private theorem k612_4 : ClosedSkeleton12 w612_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_5 : List Int := [6,-1,-6,-6,-1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_5 : ClosedSkeleton12 w612_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w612_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w612_5 28 (by decide +kernel))
private def w612_6 : List Int := [6,-1,6,6,-1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_6 : ClosedSkeleton12 w612_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_7 : List Int := [6,1,1,1,1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_7 : ClosedSkeleton12 w612_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_8 : List Int := [-1,-6,1,-6,1,-6,-1,-1,-6,-6,1,-6]
private theorem k612_8 : ClosedSkeleton12 w612_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_9 : List Int := [1,-6,-6,1,-6,-6,-1,-1,-6,-6,1,-6]
private theorem k612_9 : ClosedSkeleton12 w612_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w612_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w612_9 28 (by decide +kernel))
private def w612_10 : List Int := [-1,-1,6,-1,-1,6,-1,-1,-6,-6,1,-6]
private theorem k612_10 : ClosedSkeleton12 w612_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_11 : List Int := [-1,6,-1,6,-1,6,-1,-1,-6,-6,1,-6]
private theorem k612_11 : ClosedSkeleton12 w612_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_12 : List Int := [1,-6,-1,-6,1,6,-1,-1,-6,-6,1,-6]
private theorem k612_12 : ClosedSkeleton12 w612_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_13 : List Int := [1,-6,1,-6,1,6,-1,-1,-6,-6,1,-6]
private theorem k612_13 : ClosedSkeleton12 w612_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w612_14 : List Int := [-6,-6,-1,-1,6,6,-1,-1,-6,-6,1,-6]
private theorem k612_14 : ClosedSkeleton12 w612_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket612 : List (List Int) := [w612_0,w612_1,w612_2,w612_3,w612_4,w612_5,w612_6,w612_7,w612_8,w612_9,w612_10,w612_11,w612_12,w612_13,w612_14]
private theorem cov612 : dfaShardWords suffix612 6 = bucket612 := by decide +kernel
theorem close612 (v : List Int) (hv : v ∈ dfaShardWords suffix612 6) : ClosedSkeleton12 v := by
  rw [cov612] at hv
  simp only [bucket612,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k612_0
  · exact hv.symm ▸ k612_1
  · exact hv.symm ▸ k612_2
  · exact hv.symm ▸ k612_3
  · exact hv.symm ▸ k612_4
  · exact hv.symm ▸ k612_5
  · exact hv.symm ▸ k612_6
  · exact hv.symm ▸ k612_7
  · exact hv.symm ▸ k612_8
  · exact hv.symm ▸ k612_9
  · exact hv.symm ▸ k612_10
  · exact hv.symm ▸ k612_11
  · exact hv.symm ▸ k612_12
  · exact hv.symm ▸ k612_13
  · exact hv.symm ▸ k612_14
#print axioms close612
end AK3.Cost13.Batch
