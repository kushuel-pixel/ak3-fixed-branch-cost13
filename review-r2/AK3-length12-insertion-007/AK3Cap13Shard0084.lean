import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix84 : List Int := [-1,-6,-1,-1,-6,-1]
private def w84_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_0 : ClosedSkeleton12 w84_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_1 : List Int := [-6,-6,-1,6,-1,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_1 : ClosedSkeleton12 w84_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_2 : List Int := [-1,-1,6,1,-6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_2 : ClosedSkeleton12 w84_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 28 (by decide +kernel))
private def w84_3 : List Int := [6,1,-6,-6,-6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_3 : ClosedSkeleton12 w84_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_4 : List Int := [1,6,1,6,6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_4 : ClosedSkeleton12 w84_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_5 : List Int := [6,1,6,6,6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_5 : ClosedSkeleton12 w84_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_6 : List Int := [6,6,-1,-1,-1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_6 : ClosedSkeleton12 w84_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_7 : List Int := [-1,6,6,-1,-1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_7 : ClosedSkeleton12 w84_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_8 : List Int := [6,6,1,1,1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_8 : ClosedSkeleton12 w84_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_9 : List Int := [1,1,6,6,1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_9 : ClosedSkeleton12 w84_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_10 : List Int := [-6,-1,6,1,-6,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_10 : ClosedSkeleton12 w84_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_11 : List Int := [-6,1,1,6,1,6,-1,-6,-1,-1,-6,-1]
private theorem k84_11 : ClosedSkeleton12 w84_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w84_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 28 (by decide +kernel))
private def w84_12 : List Int := [-1,-6,-1,-1,6,6,-1,-6,-1,-1,-6,-1]
private theorem k84_12 : ClosedSkeleton12 w84_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket84 : List (List Int) := [w84_0,w84_1,w84_2,w84_3,w84_4,w84_5,w84_6,w84_7,w84_8,w84_9,w84_10,w84_11,w84_12]
private theorem cov84 : dfaShardWords suffix84 6 = bucket84 := by decide +kernel
theorem close84 (v : List Int) (hv : v ∈ dfaShardWords suffix84 6) : ClosedSkeleton12 v := by
  rw [cov84] at hv
  simp only [bucket84,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k84_0
  · exact hv.symm ▸ k84_1
  · exact hv.symm ▸ k84_2
  · exact hv.symm ▸ k84_3
  · exact hv.symm ▸ k84_4
  · exact hv.symm ▸ k84_5
  · exact hv.symm ▸ k84_6
  · exact hv.symm ▸ k84_7
  · exact hv.symm ▸ k84_8
  · exact hv.symm ▸ k84_9
  · exact hv.symm ▸ k84_10
  · exact hv.symm ▸ k84_11
  · exact hv.symm ▸ k84_12
#print axioms close84
end AK3.Cost13.Batch
