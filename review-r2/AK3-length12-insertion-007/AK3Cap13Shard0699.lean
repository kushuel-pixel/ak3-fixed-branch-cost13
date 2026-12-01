import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix699 : List Int := [-1,6,6,1,-6,-6]
private def w699_0 : List Int := [-6,1,6,-1,-1,-1,-1,6,6,1,-6,-6]
private theorem k699_0 : ClosedSkeleton12 w699_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_1 : List Int := [6,6,1,6,-1,-1,-1,6,6,1,-6,-6]
private theorem k699_1 : ClosedSkeleton12 w699_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,6,6,1,-6,-6]
private theorem k699_2 : ClosedSkeleton12 w699_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_3 : List Int := [1,1,-6,-1,6,-1,-1,6,6,1,-6,-6]
private theorem k699_3 : ClosedSkeleton12 w699_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_4 : List Int := [6,-1,-1,-6,-1,-6,-1,6,6,1,-6,-6]
private theorem k699_4 : ClosedSkeleton12 w699_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_5 : List Int := [-1,-6,1,1,-6,-6,-1,6,6,1,-6,-6]
private theorem k699_5 : ClosedSkeleton12 w699_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w699_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w699_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_5 28 (by decide +kernel))
private def w699_6 : List Int := [1,1,6,6,-1,6,-1,6,6,1,-6,-6]
private theorem k699_6 : ClosedSkeleton12 w699_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w699_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 28 (by decide +kernel))
private def w699_7 : List Int := [-1,6,6,1,1,6,-1,6,6,1,-6,-6]
private theorem k699_7 : ClosedSkeleton12 w699_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_8 : List Int := [-6,-6,-6,-6,1,6,-1,6,6,1,-6,-6]
private theorem k699_8 : ClosedSkeleton12 w699_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_9 : List Int := [6,1,-6,-1,6,6,-1,6,6,1,-6,-6]
private theorem k699_9 : ClosedSkeleton12 w699_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket699 : List (List Int) := [w699_0,w699_1,w699_2,w699_3,w699_4,w699_5,w699_6,w699_7,w699_8,w699_9]
private theorem cov699 : dfaShardWords suffix699 6 = bucket699 := by decide +kernel
theorem close699 (v : List Int) (hv : v ∈ dfaShardWords suffix699 6) : ClosedSkeleton12 v := by
  rw [cov699] at hv
  simp only [bucket699,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k699_0
  · exact hv.symm ▸ k699_1
  · exact hv.symm ▸ k699_2
  · exact hv.symm ▸ k699_3
  · exact hv.symm ▸ k699_4
  · exact hv.symm ▸ k699_5
  · exact hv.symm ▸ k699_6
  · exact hv.symm ▸ k699_7
  · exact hv.symm ▸ k699_8
  · exact hv.symm ▸ k699_9
#print axioms close699
end AK3.Cost13.Batch
