import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix865 : List Int := [-6,-1,-1,6,1,6]
private def w865_0 : List Int := [6,6,-1,6,6,-1,-6,-1,-1,6,1,6]
private theorem k865_0 : ClosedSkeleton12 w865_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_1 : List Int := [-1,6,6,6,6,-1,-6,-1,-1,6,1,6]
private theorem k865_1 : ClosedSkeleton12 w865_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_2 : List Int := [-6,1,1,-6,1,1,-6,-1,-1,6,1,6]
private theorem k865_2 : ClosedSkeleton12 w865_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_3 : List Int := [1,1,-6,-6,1,1,-6,-1,-1,6,1,6]
private theorem k865_3 : ClosedSkeleton12 w865_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_4 : List Int := [-1,6,-1,-1,-6,1,-6,-1,-1,6,1,6]
private theorem k865_4 : ClosedSkeleton12 w865_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_5 : List Int := [-6,-1,-6,1,-6,1,-6,-1,-1,6,1,6]
private theorem k865_5 : ClosedSkeleton12 w865_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_6 : List Int := [-1,6,-1,-1,6,1,-6,-1,-1,6,1,6]
private theorem k865_6 : ClosedSkeleton12 w865_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_7 : List Int := [-6,-1,-6,1,6,1,-6,-1,-1,6,1,6]
private theorem k865_7 : ClosedSkeleton12 w865_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_8 : List Int := [1,-6,-1,-6,-1,-6,-6,-1,-1,6,1,6]
private theorem k865_8 : ClosedSkeleton12 w865_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_9 : List Int := [1,-6,1,-6,-1,-6,-6,-1,-1,6,1,6]
private theorem k865_9 : ClosedSkeleton12 w865_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w865_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w865_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_9 28 (by decide +kernel))
private def w865_10 : List Int := [-1,-1,6,1,1,-6,-6,-1,-1,6,1,6]
private theorem k865_10 : ClosedSkeleton12 w865_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_11 : List Int := [6,1,-6,-6,1,-6,-6,-1,-1,6,1,6]
private theorem k865_11 : ClosedSkeleton12 w865_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w865_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w865_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w865_11 28 (by decide +kernel))
def bucket865 : List (List Int) := [w865_0,w865_1,w865_2,w865_3,w865_4,w865_5,w865_6,w865_7,w865_8,w865_9,w865_10,w865_11]
private theorem cov865 : dfaShardWords suffix865 6 = bucket865 := by decide +kernel
theorem close865 (v : List Int) (hv : v ∈ dfaShardWords suffix865 6) : ClosedSkeleton12 v := by
  rw [cov865] at hv
  simp only [bucket865,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k865_0
  · exact hv.symm ▸ k865_1
  · exact hv.symm ▸ k865_2
  · exact hv.symm ▸ k865_3
  · exact hv.symm ▸ k865_4
  · exact hv.symm ▸ k865_5
  · exact hv.symm ▸ k865_6
  · exact hv.symm ▸ k865_7
  · exact hv.symm ▸ k865_8
  · exact hv.symm ▸ k865_9
  · exact hv.symm ▸ k865_10
  · exact hv.symm ▸ k865_11
#print axioms close865
end AK3.Cost13.Batch
