import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix192 : List Int := [-1,-6,1,1,6,-1]
private def w192_0 : List Int := [-6,1,6,-1,-1,-1,-1,-6,1,1,6,-1]
private theorem k192_0 : ClosedSkeleton12 w192_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w192_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_0 28 (by decide +kernel))
private def w192_1 : List Int := [6,6,1,6,-1,-1,-1,-6,1,1,6,-1]
private theorem k192_1 : ClosedSkeleton12 w192_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,-6,1,1,6,-1]
private theorem k192_2 : ClosedSkeleton12 w192_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_3 : List Int := [1,1,-6,-1,6,-1,-1,-6,1,1,6,-1]
private theorem k192_3 : ClosedSkeleton12 w192_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w192_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_3 28 (by decide +kernel))
private def w192_4 : List Int := [6,-1,-1,-6,-1,-6,-1,-6,1,1,6,-1]
private theorem k192_4 : ClosedSkeleton12 w192_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_5 : List Int := [-1,-6,1,1,-6,-6,-1,-6,1,1,6,-1]
private theorem k192_5 : ClosedSkeleton12 w192_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_6 : List Int := [1,1,6,6,-1,6,-1,-6,1,1,6,-1]
private theorem k192_6 : ClosedSkeleton12 w192_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_7 : List Int := [-1,6,6,1,1,6,-1,-6,1,1,6,-1]
private theorem k192_7 : ClosedSkeleton12 w192_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_8 : List Int := [-6,-6,-6,-6,1,6,-1,-6,1,1,6,-1]
private theorem k192_8 : ClosedSkeleton12 w192_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_9 : List Int := [6,1,-6,-1,6,6,-1,-6,1,1,6,-1]
private theorem k192_9 : ClosedSkeleton12 w192_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket192 : List (List Int) := [w192_0,w192_1,w192_2,w192_3,w192_4,w192_5,w192_6,w192_7,w192_8,w192_9]
private theorem cov192 : dfaShardWords suffix192 6 = bucket192 := by decide +kernel
theorem close192 (v : List Int) (hv : v ∈ dfaShardWords suffix192 6) : ClosedSkeleton12 v := by
  rw [cov192] at hv
  simp only [bucket192,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k192_0
  · exact hv.symm ▸ k192_1
  · exact hv.symm ▸ k192_2
  · exact hv.symm ▸ k192_3
  · exact hv.symm ▸ k192_4
  · exact hv.symm ▸ k192_5
  · exact hv.symm ▸ k192_6
  · exact hv.symm ▸ k192_7
  · exact hv.symm ▸ k192_8
  · exact hv.symm ▸ k192_9
#print axioms close192
end AK3.Cost13.Batch
