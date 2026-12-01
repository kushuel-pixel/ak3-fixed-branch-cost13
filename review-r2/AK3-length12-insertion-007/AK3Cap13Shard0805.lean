import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix805 : List Int := [-6,1,6,6,-1,6]
private def w805_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,1,6,6,-1,6]
private theorem k805_0 : ClosedSkeleton12 w805_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_1 : List Int := [1,1,6,1,-6,-1,-6,1,6,6,-1,6]
private theorem k805_1 : ClosedSkeleton12 w805_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_2 : List Int := [-1,6,1,-6,-6,-1,-6,1,6,6,-1,6]
private theorem k805_2 : ClosedSkeleton12 w805_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_3 : List Int := [1,1,6,1,6,-1,-6,1,6,6,-1,6]
private theorem k805_3 : ClosedSkeleton12 w805_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w805_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 28 (by decide +kernel))
private def w805_4 : List Int := [-1,6,1,6,6,-1,-6,1,6,6,-1,6]
private theorem k805_4 : ClosedSkeleton12 w805_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_5 : List Int := [-6,-1,-6,1,1,1,-6,1,6,6,-1,6]
private theorem k805_5 : ClosedSkeleton12 w805_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_6 : List Int := [-1,-1,6,-1,-6,1,-6,1,6,6,-1,6]
private theorem k805_6 : ClosedSkeleton12 w805_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_7 : List Int := [1,6,-1,6,6,1,-6,1,6,6,-1,6]
private theorem k805_7 : ClosedSkeleton12 w805_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,1,6,6,-1,6]
private theorem k805_8 : ClosedSkeleton12 w805_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,1,6,6,-1,6]
private theorem k805_9 : ClosedSkeleton12 w805_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket805 : List (List Int) := [w805_0,w805_1,w805_2,w805_3,w805_4,w805_5,w805_6,w805_7,w805_8,w805_9]
private theorem cov805 : dfaShardWords suffix805 6 = bucket805 := by decide +kernel
theorem close805 (v : List Int) (hv : v ∈ dfaShardWords suffix805 6) : ClosedSkeleton12 v := by
  rw [cov805] at hv
  simp only [bucket805,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k805_0
  · exact hv.symm ▸ k805_1
  · exact hv.symm ▸ k805_2
  · exact hv.symm ▸ k805_3
  · exact hv.symm ▸ k805_4
  · exact hv.symm ▸ k805_5
  · exact hv.symm ▸ k805_6
  · exact hv.symm ▸ k805_7
  · exact hv.symm ▸ k805_8
  · exact hv.symm ▸ k805_9
#print axioms close805
end AK3.Cost13.Batch
