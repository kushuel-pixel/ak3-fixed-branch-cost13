import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix782 : List Int := [-6,-6,-6,-6,-1,6]
private def w782_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-6,-6,-6,-1,6]
private theorem k782_0 : ClosedSkeleton12 w782_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_1 : List Int := [-6,1,1,6,-1,-1,-6,-6,-6,-6,-1,6]
private theorem k782_1 : ClosedSkeleton12 w782_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_2 : List Int := [6,1,6,-1,-6,-1,-6,-6,-6,-6,-1,6]
private theorem k782_2 : ClosedSkeleton12 w782_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_3 : List Int := [1,-6,-1,-1,6,-1,-6,-6,-6,-6,-1,6]
private theorem k782_3 : ClosedSkeleton12 w782_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_4 : List Int := [1,-6,1,1,6,-1,-6,-6,-6,-6,-1,6]
private theorem k782_4 : ClosedSkeleton12 w782_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_5 : List Int := [1,1,1,1,1,1,-6,-6,-6,-6,-1,6]
private theorem k782_5 : ClosedSkeleton12 w782_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_6 : List Int := [6,6,-1,-6,-6,1,-6,-6,-6,-6,-1,6]
private theorem k782_6 : ClosedSkeleton12 w782_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_7 : List Int := [1,6,1,-6,-1,-6,-6,-6,-6,-6,-1,6]
private theorem k782_7 : ClosedSkeleton12 w782_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_8 : List Int := [6,-1,-6,-6,1,-6,-6,-6,-6,-6,-1,6]
private theorem k782_8 : ClosedSkeleton12 w782_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w782_9 : List Int := [6,-1,6,6,1,-6,-6,-6,-6,-6,-1,6]
private theorem k782_9 : ClosedSkeleton12 w782_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w782_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_9 28 (by decide +kernel))
private def w782_10 : List Int := [-1,6,6,1,-6,-6,-6,-6,-6,-6,-1,6]
private theorem k782_10 : ClosedSkeleton12 w782_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w782_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w782_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w782_10 28 (by decide +kernel))
private def w782_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-1,6]
private theorem k782_11 : ClosedSkeleton12 w782_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket782 : List (List Int) := [w782_0,w782_1,w782_2,w782_3,w782_4,w782_5,w782_6,w782_7,w782_8,w782_9,w782_10,w782_11]
private theorem cov782 : dfaShardWords suffix782 6 = bucket782 := by decide +kernel
theorem close782 (v : List Int) (hv : v ∈ dfaShardWords suffix782 6) : ClosedSkeleton12 v := by
  rw [cov782] at hv
  simp only [bucket782,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k782_0
  · exact hv.symm ▸ k782_1
  · exact hv.symm ▸ k782_2
  · exact hv.symm ▸ k782_3
  · exact hv.symm ▸ k782_4
  · exact hv.symm ▸ k782_5
  · exact hv.symm ▸ k782_6
  · exact hv.symm ▸ k782_7
  · exact hv.symm ▸ k782_8
  · exact hv.symm ▸ k782_9
  · exact hv.symm ▸ k782_10
  · exact hv.symm ▸ k782_11
#print axioms close782
end AK3.Cost13.Batch
