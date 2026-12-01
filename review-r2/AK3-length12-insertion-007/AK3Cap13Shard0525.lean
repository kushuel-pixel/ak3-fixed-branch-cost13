import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix525 : List Int := [-1,-6,1,-6,-1,-6]
private def w525_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,1,-6,-1,-6]
private theorem k525_0 : ClosedSkeleton12 w525_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_1 : List Int := [-6,1,6,6,6,-1,-1,-6,1,-6,-1,-6]
private theorem k525_1 : ClosedSkeleton12 w525_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_2 : List Int := [-6,1,1,6,1,-6,-1,-6,1,-6,-1,-6]
private theorem k525_2 : ClosedSkeleton12 w525_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,1,-6,-1,-6]
private theorem k525_3 : ClosedSkeleton12 w525_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,1,-6,-1,-6]
private theorem k525_4 : ClosedSkeleton12 w525_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,1,-6,-1,-6]
private theorem k525_5 : ClosedSkeleton12 w525_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_6 : List Int := [-6,-6,1,1,1,6,-1,-6,1,-6,-1,-6]
private theorem k525_6 : ClosedSkeleton12 w525_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_7 : List Int := [6,1,1,-6,1,6,-1,-6,1,-6,-1,-6]
private theorem k525_7 : ClosedSkeleton12 w525_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_8 : List Int := [6,1,1,6,1,6,-1,-6,1,-6,-1,-6]
private theorem k525_8 : ClosedSkeleton12 w525_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w525_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 28 (by decide +kernel))
private def w525_9 : List Int := [-6,-1,6,1,6,6,-1,-6,1,-6,-1,-6]
private theorem k525_9 : ClosedSkeleton12 w525_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket525 : List (List Int) := [w525_0,w525_1,w525_2,w525_3,w525_4,w525_5,w525_6,w525_7,w525_8,w525_9]
private theorem cov525 : dfaShardWords suffix525 6 = bucket525 := by decide +kernel
theorem close525 (v : List Int) (hv : v ∈ dfaShardWords suffix525 6) : ClosedSkeleton12 v := by
  rw [cov525] at hv
  simp only [bucket525,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k525_0
  · exact hv.symm ▸ k525_1
  · exact hv.symm ▸ k525_2
  · exact hv.symm ▸ k525_3
  · exact hv.symm ▸ k525_4
  · exact hv.symm ▸ k525_5
  · exact hv.symm ▸ k525_6
  · exact hv.symm ▸ k525_7
  · exact hv.symm ▸ k525_8
  · exact hv.symm ▸ k525_9
#print axioms close525
end AK3.Cost13.Batch
