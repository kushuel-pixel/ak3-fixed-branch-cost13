import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix869 : List Int := [-6,-6,-1,6,1,6]
private def w869_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-6,-1,6,1,6]
private theorem k869_0 : ClosedSkeleton12 w869_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_1 : List Int := [1,-6,1,-6,-1,-1,-6,-6,-1,6,1,6]
private theorem k869_1 : ClosedSkeleton12 w869_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-6,-1,6,1,6]
private theorem k869_2 : ClosedSkeleton12 w869_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_3 : List Int := [-1,6,-1,6,1,1,-6,-6,-1,6,1,6]
private theorem k869_3 : ClosedSkeleton12 w869_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_4 : List Int := [1,6,6,-1,-6,1,-6,-6,-1,6,1,6]
private theorem k869_4 : ClosedSkeleton12 w869_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w869_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w869_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w869_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w869_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w869_4 28 (by decide +kernel))
private def w869_5 : List Int := [1,6,6,1,-6,1,-6,-6,-1,6,1,6]
private theorem k869_5 : ClosedSkeleton12 w869_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_6 : List Int := [1,1,1,1,6,1,-6,-6,-1,6,1,6]
private theorem k869_6 : ClosedSkeleton12 w869_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-6,-1,6,1,6]
private theorem k869_7 : ClosedSkeleton12 w869_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_8 : List Int := [6,6,1,-6,1,-6,-6,-6,-1,6,1,6]
private theorem k869_8 : ClosedSkeleton12 w869_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_9 : List Int := [1,6,1,-6,-6,-6,-6,-6,-1,6,1,6]
private theorem k869_9 : ClosedSkeleton12 w869_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket869 : List (List Int) := [w869_0,w869_1,w869_2,w869_3,w869_4,w869_5,w869_6,w869_7,w869_8,w869_9]
private theorem cov869 : dfaShardWords suffix869 6 = bucket869 := by decide +kernel
theorem close869 (v : List Int) (hv : v ∈ dfaShardWords suffix869 6) : ClosedSkeleton12 v := by
  rw [cov869] at hv
  simp only [bucket869,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k869_0
  · exact hv.symm ▸ k869_1
  · exact hv.symm ▸ k869_2
  · exact hv.symm ▸ k869_3
  · exact hv.symm ▸ k869_4
  · exact hv.symm ▸ k869_5
  · exact hv.symm ▸ k869_6
  · exact hv.symm ▸ k869_7
  · exact hv.symm ▸ k869_8
  · exact hv.symm ▸ k869_9
#print axioms close869
end AK3.Cost13.Batch
