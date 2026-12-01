import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix697 : List Int := [-6,1,6,1,-6,-6]
private def w697_0 : List Int := [6,6,-1,6,6,-1,-6,1,6,1,-6,-6]
private theorem k697_0 : ClosedSkeleton12 w697_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w697_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 28 (by decide +kernel))
private def w697_1 : List Int := [-1,6,6,6,6,-1,-6,1,6,1,-6,-6]
private theorem k697_1 : ClosedSkeleton12 w697_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_2 : List Int := [-6,1,1,-6,1,1,-6,1,6,1,-6,-6]
private theorem k697_2 : ClosedSkeleton12 w697_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_3 : List Int := [1,1,-6,-6,1,1,-6,1,6,1,-6,-6]
private theorem k697_3 : ClosedSkeleton12 w697_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_4 : List Int := [-1,6,-1,-1,-6,1,-6,1,6,1,-6,-6]
private theorem k697_4 : ClosedSkeleton12 w697_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_5 : List Int := [-6,-1,-6,1,-6,1,-6,1,6,1,-6,-6]
private theorem k697_5 : ClosedSkeleton12 w697_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_6 : List Int := [-1,6,-1,-1,6,1,-6,1,6,1,-6,-6]
private theorem k697_6 : ClosedSkeleton12 w697_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_7 : List Int := [-6,-1,-6,1,6,1,-6,1,6,1,-6,-6]
private theorem k697_7 : ClosedSkeleton12 w697_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_8 : List Int := [1,-6,-1,-6,-1,-6,-6,1,6,1,-6,-6]
private theorem k697_8 : ClosedSkeleton12 w697_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_8 28 (by decide +kernel))
private def w697_9 : List Int := [1,-6,1,-6,-1,-6,-6,1,6,1,-6,-6]
private theorem k697_9 : ClosedSkeleton12 w697_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_10 : List Int := [-1,-1,6,1,1,-6,-6,1,6,1,-6,-6]
private theorem k697_10 : ClosedSkeleton12 w697_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_10 28 (by decide +kernel))
private def w697_11 : List Int := [6,1,-6,-6,1,-6,-6,1,6,1,-6,-6]
private theorem k697_11 : ClosedSkeleton12 w697_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket697 : List (List Int) := [w697_0,w697_1,w697_2,w697_3,w697_4,w697_5,w697_6,w697_7,w697_8,w697_9,w697_10,w697_11]
private theorem cov697 : dfaShardWords suffix697 6 = bucket697 := by decide +kernel
theorem close697 (v : List Int) (hv : v ∈ dfaShardWords suffix697 6) : ClosedSkeleton12 v := by
  rw [cov697] at hv
  simp only [bucket697,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k697_0
  · exact hv.symm ▸ k697_1
  · exact hv.symm ▸ k697_2
  · exact hv.symm ▸ k697_3
  · exact hv.symm ▸ k697_4
  · exact hv.symm ▸ k697_5
  · exact hv.symm ▸ k697_6
  · exact hv.symm ▸ k697_7
  · exact hv.symm ▸ k697_8
  · exact hv.symm ▸ k697_9
  · exact hv.symm ▸ k697_10
  · exact hv.symm ▸ k697_11
#print axioms close697
end AK3.Cost13.Batch
