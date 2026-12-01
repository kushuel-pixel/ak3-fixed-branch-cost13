import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix960 : List Int := [-1,6,1,6,6,6]
private def w960_0 : List Int := [-1,-1,-6,-1,-1,-1,-1,6,1,6,6,6]
private theorem k960_0 : ClosedSkeleton12 w960_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_1 : List Int := [1,1,1,1,-6,-1,-1,6,1,6,6,6]
private theorem k960_1 : ClosedSkeleton12 w960_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_2 : List Int := [-1,-6,-6,-6,-1,-6,-1,6,1,6,6,6]
private theorem k960_2 : ClosedSkeleton12 w960_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_3 : List Int := [6,6,-1,6,-1,-6,-1,6,1,6,6,6]
private theorem k960_3 : ClosedSkeleton12 w960_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w960_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_3 28 (by decide +kernel))
private def w960_4 : List Int := [-1,6,6,6,-1,-6,-1,6,1,6,6,6]
private theorem k960_4 : ClosedSkeleton12 w960_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w960_4 28 (by decide +kernel))
private def w960_5 : List Int := [-6,-1,6,1,1,-6,-1,6,1,6,6,6]
private theorem k960_5 : ClosedSkeleton12 w960_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_6 : List Int := [1,-6,-1,-6,-6,-6,-1,6,1,6,6,6]
private theorem k960_6 : ClosedSkeleton12 w960_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_7 : List Int := [1,-6,1,-6,-6,-6,-1,6,1,6,6,6]
private theorem k960_7 : ClosedSkeleton12 w960_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_8 : List Int := [1,6,-1,-1,-1,6,-1,6,1,6,6,6]
private theorem k960_8 : ClosedSkeleton12 w960_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_9 : List Int := [-6,-6,1,6,-1,6,-1,6,1,6,6,6]
private theorem k960_9 : ClosedSkeleton12 w960_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w960_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w960_9 28 (by decide +kernel))
private def w960_10 : List Int := [1,6,1,1,1,6,-1,6,1,6,6,6]
private theorem k960_10 : ClosedSkeleton12 w960_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_11 : List Int := [6,1,6,1,1,6,-1,6,1,6,6,6]
private theorem k960_11 : ClosedSkeleton12 w960_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_12 : List Int := [-6,-6,-6,1,6,6,-1,6,1,6,6,6]
private theorem k960_12 : ClosedSkeleton12 w960_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_13 : List Int := [6,6,6,1,6,6,-1,6,1,6,6,6]
private theorem k960_13 : ClosedSkeleton12 w960_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_14 : List Int := [1,-6,-1,6,6,6,-1,6,1,6,6,6]
private theorem k960_14 : ClosedSkeleton12 w960_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w960_15 : List Int := [1,-6,1,6,6,6,-1,6,1,6,6,6]
private theorem k960_15 : ClosedSkeleton12 w960_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket960 : List (List Int) := [w960_0,w960_1,w960_2,w960_3,w960_4,w960_5,w960_6,w960_7,w960_8,w960_9,w960_10,w960_11,w960_12,w960_13,w960_14,w960_15]
private theorem cov960 : dfaShardWords suffix960 6 = bucket960 := by decide +kernel
theorem close960 (v : List Int) (hv : v ∈ dfaShardWords suffix960 6) : ClosedSkeleton12 v := by
  rw [cov960] at hv
  simp only [bucket960,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k960_0
  · exact hv.symm ▸ k960_1
  · exact hv.symm ▸ k960_2
  · exact hv.symm ▸ k960_3
  · exact hv.symm ▸ k960_4
  · exact hv.symm ▸ k960_5
  · exact hv.symm ▸ k960_6
  · exact hv.symm ▸ k960_7
  · exact hv.symm ▸ k960_8
  · exact hv.symm ▸ k960_9
  · exact hv.symm ▸ k960_10
  · exact hv.symm ▸ k960_11
  · exact hv.symm ▸ k960_12
  · exact hv.symm ▸ k960_13
  · exact hv.symm ▸ k960_14
  · exact hv.symm ▸ k960_15
#print axioms close960
end AK3.Cost13.Batch
